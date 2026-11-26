import os
import heapq
import html as html_lib
import sqlite3
from collections import deque
from datetime import datetime
from werkzeug.security import generate_password_hash, check_password_hash
from flask import (
    Flask,
    render_template_string,
    request,
    redirect,
    url_for,
    session,
    flash,
    jsonify,
)

app = Flask(__name__)
app.secret_key = os.environ.get("ZENITH_SECRET_KEY", "zenith_dsa_build_2026")
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"

SOLE_ADMIN_USERNAMES = {"sai"}
SOLE_ADMIN_EMAILS = {"sai@zenith.local"}
DEFAULT_ADMIN_USERNAME = "sai"
DEFAULT_ADMIN_PASSWORD = "sai123"

BASE_DIR = os.path.abspath(os.path.dirname(__file__))
DB_PATH = os.path.join(BASE_DIR, "zenith_dsa.db")


def esc(text):
    if text is None:
        return ""
    return html_lib.escape(str(text))


# ==============================================================================
# PERSISTENCE LAYER (SQLite Storage Only)
# ==============================================================================
def get_db():
    conn = sqlite3.connect(DB_PATH, timeout=15)
    conn.row_factory = sqlite3.Row
    return conn


def ensure_columns(conn, table_name, required_cols):
    try:
        existing = {r[1] for r in conn.execute(f"PRAGMA table_info({table_name})").fetchall()}
        for col_name, col_def in required_cols:
            if col_name not in existing:
                conn.execute(f"ALTER TABLE {table_name} ADD COLUMN {col_name} {col_def}")
    except Exception:
        pass


def init_db():
    conn = get_db()
    try:
        c = conn.cursor()

        c.execute("""
            CREATE TABLE IF NOT EXISTS users (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                full_name TEXT NOT NULL,
                username TEXT UNIQUE NOT NULL,
                email TEXT UNIQUE NOT NULL,
                course TEXT DEFAULT '',
                study_year TEXT DEFAULT '',
                password_hash TEXT NOT NULL,
                bio TEXT DEFAULT '',
                skills TEXT DEFAULT '',
                is_admin INTEGER DEFAULT 0,
                created_at TEXT DEFAULT CURRENT_TIMESTAMP
            )
        """)

        ensure_columns(conn, "users", [
            ("course", "TEXT DEFAULT ''"),
            ("study_year", "TEXT DEFAULT ''"),
            ("is_admin", "INTEGER DEFAULT 0"),
        ])

        # Undirected accepted connections G(V, E) stored as symmetric pairs
        c.execute("""
            CREATE TABLE IF NOT EXISTS connections (
                user_a_id INTEGER NOT NULL,
                user_b_id INTEGER NOT NULL,
                created_at TEXT DEFAULT CURRENT_TIMESTAMP,
                PRIMARY KEY (user_a_id, user_b_id)
            )
        """)

        # Directed pending connection requests: sender_id -> receiver_id
        c.execute("""
            CREATE TABLE IF NOT EXISTS connection_requests (
                sender_id INTEGER NOT NULL,
                receiver_id INTEGER NOT NULL,
                created_at TEXT DEFAULT CURRENT_TIMESTAMP,
                PRIMARY KEY (sender_id, receiver_id)
            )
        """)

        c.execute("""
            CREATE TABLE IF NOT EXISTS posts (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                user_id INTEGER NOT NULL,
                content TEXT NOT NULL,
                likes_count INTEGER DEFAULT 0,
                created_at TEXT NOT NULL
            )
        """)

        c.execute("""
            CREATE TABLE IF NOT EXISTS post_likes (
                user_id INTEGER NOT NULL,
                post_id INTEGER NOT NULL,
                PRIMARY KEY (user_id, post_id)
            )
        """)

        # Ensure default admin account ("sai" / "sai123") exists with hashed password
        existing_admin = conn.execute(
            "SELECT id FROM users WHERE LOWER(username) = ?",
            (DEFAULT_ADMIN_USERNAME.lower(),),
        ).fetchone()
        if existing_admin:
            conn.execute(
                "UPDATE users SET password_hash = ?, is_admin = 1 WHERE id = ?",
                (generate_password_hash(DEFAULT_ADMIN_PASSWORD), existing_admin["id"]),
            )
        else:
            conn.execute(
                """
                INSERT INTO users (full_name, username, email, password_hash, bio, is_admin)
                VALUES (?, ?, ?, ?, ?, 1)
                """,
                (
                    "Sai (Admin)",
                    DEFAULT_ADMIN_USERNAME,
                    "sai@zenith.local",
                    generate_password_hash(DEFAULT_ADMIN_PASSWORD),
                    "System Administrator",
                ),
            )

        conn.commit()
    finally:
        conn.close()


init_db()


# ==============================================================================
# CORE DSA ENGINE (Interface-Independent Graph, BFS, Queue, Trie, Hash, Heap)
# ==============================================================================
class TrieNode:
    def __init__(self):
        self.children = {}
        self.user_ids = set()


class PrefixTrie:
    """Trie data structure supporting prefix search suggestions as you type."""

    def __init__(self):
        self.root = TrieNode()

    def insert(self, term, user_id):
        if not term:
            return
        curr = self.root
        for ch in term.lower():
            if ch not in curr.children:
                curr.children[ch] = TrieNode()
            curr = curr.children[ch]
            curr.user_ids.add(user_id)

    def search_prefix(self, prefix):
        if not prefix:
            return set()
        curr = self.root
        for ch in prefix.lower():
            if ch not in curr.children:
                return set()
            curr = curr.children[ch]
        return set(curr.user_ids)


class SocialGraphDSA:
    """
    Core in-memory DSA engine (decoupled from Flask routes and HTML templates):
    - Hash tables: users_by_id, users_by_username
    - Undirected graph adjacency list: adj[user_id] -> set of connected user_ids
    - FIFO queues (deque): incoming_queues[user_id], outgoing_queues[user_id],
      and notifications_queue[user_id]
    - Prefix Trie: trie for prefix search on full names and usernames
    - Max-heap (via heapq with negative post IDs): feed merger for connections
    """

    def __init__(self):
        self.users_by_id = {}
        self.users_by_username = {}
        self.adj = {}
        self.pending_out = {}
        self.pending_in = {}
        self.incoming_queues = {}
        self.outgoing_queues = {}
        self.notifications_queue = {}
        self.posts_by_user = {}
        self.trie = PrefixTrie()
        self.reload_from_db()

    def _push_notification(self, user_id, message):
        if user_id not in self.notifications_queue:
            self.notifications_queue[user_id] = deque()
        self.notifications_queue[user_id].append(message)

    def get_notifications(self, user_id):
        return list(self.notifications_queue.get(user_id, deque()))

    def reload_from_db(self):
        self.users_by_id.clear()
        self.users_by_username.clear()
        self.adj.clear()
        self.pending_out.clear()
        self.pending_in.clear()
        self.incoming_queues.clear()
        self.outgoing_queues.clear()
        self.notifications_queue.clear()
        self.posts_by_user.clear()
        self.trie = PrefixTrie()

        conn = get_db()
        try:
            users = conn.execute("SELECT * FROM users").fetchall()
            for u in users:
                ud = dict(u)
                uid = ud["id"]
                self.users_by_id[uid] = ud
                self.users_by_username[ud["username"].lower()] = uid
                self.adj[uid] = set()
                self.pending_out[uid] = set()
                self.pending_in[uid] = set()
                self.incoming_queues[uid] = deque()
                self.outgoing_queues[uid] = deque()
                self.notifications_queue[uid] = deque()
                self.posts_by_user[uid] = []

                self.trie.insert(ud["username"], uid)
                self.trie.insert(ud["full_name"], uid)
                for word in (ud["full_name"] or "").split():
                    self.trie.insert(word, uid)

            edges = conn.execute("SELECT user_a_id, user_b_id FROM connections ORDER BY created_at ASC").fetchall()
            for e in edges:
                a, b = e["user_a_id"], e["user_b_id"]
                if a != b and a in self.adj and b in self.adj:
                    self.adj[a].add(b)
                    self.adj[b].add(a)

            reqs = conn.execute(
                "SELECT sender_id, receiver_id FROM connection_requests ORDER BY created_at ASC, rowid ASC"
            ).fetchall()
            for r in reqs:
                s, rec = r["sender_id"], r["receiver_id"]
                if s != rec and s in self.pending_out and rec in self.pending_in:
                    self.pending_out[s].add(rec)
                    self.pending_in[rec].add(s)
                    self.outgoing_queues[s].append(rec)
                    self.incoming_queues[rec].append(s)
                    sender_name = self.users_by_id[s]["username"]
                    self._push_notification(rec, f"Pending connection request from @{sender_name}")

            posts = conn.execute(
                """
                SELECT posts.*, users.username, users.full_name
                FROM posts JOIN users ON posts.user_id = users.id
                ORDER BY posts.id DESC
                """
            ).fetchall()
            for p in posts:
                pd = dict(p)
                if pd["user_id"] in self.posts_by_user:
                    self.posts_by_user[pd["user_id"]].append(pd)
        finally:
            conn.close()

    def get_connections(self, user_id):
        return set(self.adj.get(user_id, set()))

    def get_mutual_connections(self, user_a, user_b):
        mut_ids = self.get_connections(user_a) & self.get_connections(user_b)
        return [self.users_by_id[mid] for mid in mut_ids if mid in self.users_by_id]

    def bfs_degree_and_path(self, start_id, target_id):
        """
        Breadth-First Search over the undirected graph G(V, E) to compute
        connection degree (1st, 2nd, 3rd, ...) and one shortest path chain.
        """
        if start_id not in self.adj or target_id not in self.adj:
            return None, []
        if start_id == target_id:
            return 0, [self.users_by_id[start_id]]

        queue = deque([(start_id, 0, [start_id])])
        visited = {start_id}

        while queue:
            curr, dist, path = queue.popleft()
            for nxt in sorted(self.adj.get(curr, set())):
                if nxt == target_id:
                    full_path = path + [nxt]
                    return dist + 1, [self.users_by_id[nid] for nid in full_path if nid in self.users_by_id]
                if nxt not in visited:
                    visited.add(nxt)
                    queue.append((nxt, dist + 1, path + [nxt]))

        return None, []

    @staticmethod
    def format_degree_label(degree):
        if degree is None:
            return "Not connected"
        if degree == 0:
            return "Self"
        if degree == 1:
            return "1st degree"
        if degree == 2:
            return "2nd degree"
        if degree == 3:
            return "3rd degree"
        return f"{degree}th degree"

    def people_you_may_know(self, user_id, limit=8):
        """
        Ranks non-connected users using Jaccard similarity on connection neighborhoods,
        with shared skills as a secondary tie-breaker.
        """
        my_conn = self.get_connections(user_id)
        my_skills = {
            s.strip().lower()
            for s in (self.users_by_id.get(user_id, {}).get("skills") or "").split(",")
            if s.strip()
        }

        scored = []
        for cand_id, cand in self.users_by_id.items():
            if cand_id == user_id or cand_id in my_conn:
                continue

            cand_conn = self.get_connections(cand_id)
            inter = len(my_conn & cand_conn)
            union = len(my_conn | cand_conn)
            jaccard = (inter / union) if union > 0 else 0.0

            cand_skills = {
                s.strip().lower()
                for s in (cand.get("skills") or "").split(",")
                if s.strip()
            }
            shared_skills = len(my_skills & cand_skills)

            if inter > 0 or shared_skills > 0 or not my_conn:
                scored.append((jaccard, shared_skills, inter, cand))

        scored.sort(key=lambda item: (item[0], item[1], item[2], item[3]["id"]), reverse=True)
        return [
            {
                "user": item[3],
                "mutual_count": item[2],
                "shared_skills": item[1],
                "jaccard": round(item[0], 2),
            }
            for item in scored[:limit]
        ]

    def search_suggestions(self, query):
        """Prefix search via Trie + substring fallback across usernames, names, and skills."""
        q = (query or "").strip().lower()
        if not q:
            return []

        matched_ids = set(self.trie.search_prefix(q))
        for uid, u in self.users_by_id.items():
            haystack = " ".join([
                u.get("username") or "",
                u.get("full_name") or "",
                u.get("skills") or "",
                u.get("course") or "",
            ]).lower()
            if q in haystack:
                matched_ids.add(uid)

        results = [self.users_by_id[uid] for uid in matched_ids if uid in self.users_by_id]
        results.sort(key=lambda u: (0 if u["username"].lower().startswith(q) else 1, u["username"].lower()))
        return results

    def build_connections_feed_heap(self, user_id, include_self=True):
        """
        Merges posts from connections (and optionally the user themselves) newest-first
        using a max-heap keyed by post ID.
        """
        source_ids = self.get_connections(user_id)
        if include_self:
            source_ids = source_ids | {user_id}

        max_heap = []
        for sid in source_ids:
            for p in self.posts_by_user.get(sid, []):
                heapq.heappush(max_heap, (-p["id"], p))

        merged = []
        while max_heap:
            _, post_obj = heapq.heappop(max_heap)
            merged.append(post_obj)
        return merged


dsa_engine = SocialGraphDSA()


def is_sole_admin_user(user_row):
    if not user_row:
        return False
    uname = (user_row["username"] or "").strip().lower()
    email = (user_row["email"] or "").strip().lower()
    is_adm = user_row["is_admin"] if "is_admin" in user_row.keys() else 0
    return bool(
        is_adm == 1
        or uname in SOLE_ADMIN_USERNAMES
        or email in SOLE_ADMIN_EMAILS
    )


def current_user():
    uid = session.get("user_id")
    if not uid:
        return None
    if uid not in dsa_engine.users_by_id:
        dsa_engine.reload_from_db()
    conn = get_db()
    try:
        return conn.execute("SELECT * FROM users WHERE id = ?", (uid,)).fetchone()
    finally:
        conn.close()


def render_avatar(full_name, size="sm"):
    cls = "avatar avatar-lg" if size == "lg" else "avatar"
    name_safe = esc(full_name)
    initial = name_safe[0].upper() if name_safe else "Z"
    return f'<div class="{cls}">{initial}</div>'


BASE_HTML = """
<!DOCTYPE html>
<html lang="en" data-theme="dark">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0, viewport-fit=cover">
    <title>ZENITH App — Campus Network & Ideas</title>
    <link href="https://cdnjs.cloudflare.com/ajax/libs/font-awesome/6.5.0/css/all.min.css" rel="stylesheet">
    <style>
        :root {
            --bg-main: #000000;
            --bg-card: #121212;
            --bg-input: #1c1c1e;
            --bg-pill: #18181b;
            --border-color: #262626;
            --text-primary: #ffffff;
            --text-secondary: #a1a1aa;
            --accent-blue: #0a66c2;
            --accent-blue-hover: #004182;
        }

        * { box-sizing: border-box; margin: 0; padding: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif; }
        body { background-color: var(--bg-main); color: var(--text-primary); padding-top: 0; padding-bottom: 84px; }

        .topbar {
            position: sticky; top: 0; z-index: 100;
            background: var(--bg-card);
            border-bottom: 1px solid var(--border-color);
            padding: 12px 18px; display: flex; justify-content: space-between; align-items: center;
        }
        .brand { font-size: 21px; font-weight: 900; letter-spacing: 1px; color: var(--text-primary); text-decoration: none; display: inline-flex; align-items: center; gap: 8px; }
        .top-icons { display: flex; gap: 16px; align-items: center; }
        .top-icons a, .top-icons button { color: var(--text-primary); background: none; border: none; font-size: 18px; text-decoration: none; cursor: pointer; }

        .container { max-width: 620px; margin: 0 auto; padding: 14px; }

        .card {
            background: var(--bg-card); border: 1px solid var(--border-color);
            border-radius: 14px; padding: 16px; margin-bottom: 14px;
        }

        input, textarea, select {
            width: 100%; background: var(--bg-input); border: 1px solid var(--border-color);
            color: var(--text-primary); padding: 11px 13px; border-radius: 10px; font-size: 14px; margin-bottom: 10px;
        }
        input:focus, textarea:focus, select:focus { outline: none; border-color: var(--accent-blue); }

        .btn {
            display: inline-flex; align-items: center; justify-content: center; gap: 6px;
            padding: 9px 16px; border-radius: 10px; border: none;
            font-weight: 600; font-size: 13px; cursor: pointer; text-align: center; text-decoration: none;
        }
        .btn-blue { background: var(--accent-blue); color: #ffffff; }
        .btn-blue:hover { background: var(--accent-blue-hover); }
        .btn-outline { background: transparent; border: 1px solid var(--border-color); color: var(--text-primary); }
        .btn-outline:hover { background: var(--bg-pill); }
        .btn-pill { border-radius: 25px; padding: 7px 16px; }
        .btn-block { width: 100%; }
        .btn-danger-text { background: none; border: none; color: #ef4444; font-size: 13px; cursor: pointer; }

        .avatar {
            width: 44px; height: 44px; border-radius: 50%;
            background: linear-gradient(135deg, #0a66c2, #8b5cf6, #ec4899);
            display: flex; align-items: center; justify-content: center;
            font-weight: 700; font-size: 17px; color: #ffffff; flex-shrink: 0;
        }
        .avatar-lg { width: 80px; height: 80px; font-size: 30px; }

        .post-header { display: flex; justify-content: space-between; align-items: center; margin-bottom: 10px; }
        .post-user { display: flex; align-items: center; gap: 10px; }
        .post-actions {
            display: flex; justify-content: flex-start; gap: 20px; align-items: center;
            margin-top: 12px; padding-top: 10px; border-top: 1px solid var(--border-color);
        }
        .action-btn {
            background: none; border: none; color: var(--text-primary); font-size: 16px;
            cursor: pointer; display: inline-flex; align-items: center; gap: 6px; text-decoration: none;
        }
        .liked-red { color: #ef4444 !important; }

        .badge {
            display: inline-flex; align-items: center; gap: 5px;
            background: var(--bg-pill); color: var(--text-primary); border: 1px solid var(--border-color);
            padding: 5px 12px; border-radius: 20px; font-size: 12px; font-weight: 600; margin-right: 6px; margin-bottom: 6px;
        }
        .badge-green { background: rgba(16, 185, 129, 0.15); color: #10b981; border-color: rgba(16, 185, 129, 0.35); }
        .list-row { display: flex; justify-content: space-between; align-items: center; gap: 10px; padding: 11px 0; border-bottom: 1px solid var(--border-color); }
        .list-row:last-child { border-bottom: none; }

        .bottom-nav {
            position: fixed; bottom: 0; left: 0; right: 0; z-index: 100;
            background: var(--bg-card); border-top: 1px solid var(--border-color);
            display: flex; justify-content: space-around; align-items: center; padding: 9px 0;
        }
        .bottom-nav a { color: var(--text-secondary); font-size: 19px; text-decoration: none; display: flex; flex-direction: column; align-items: center; gap: 3px; }
        .bottom-nav a.active { color: var(--accent-blue); }
        .bottom-nav span { font-size: 10px; font-weight: 600; }

        .flash { background: var(--accent-blue); color: #ffffff; padding: 10px 14px; border-radius: 10px; margin-bottom: 14px; font-size: 13px; }

        .modal {
            display: none; position: fixed; inset: 0; background: rgba(0,0,0,0.92);
            z-index: 300; align-items: center; justify-content: center; padding: 14px;
        }
        .modal-content {
            background: var(--bg-card); border: 1px solid var(--border-color); border-radius: 16px;
            width: 100%; max-width: 520px; padding: 20px; max-height: 90vh; overflow-y: auto;
        }
        .suggestion-box {
            background: var(--bg-card); border: 1px solid var(--border-color);
            border-radius: 12px; margin-top: 8px; overflow: hidden;
        }
        .suggestion-item {
            display: flex; justify-content: space-between; align-items: center;
            padding: 10px 12px; border-bottom: 1px solid var(--border-color);
            text-decoration: none; color: var(--text-primary); font-size: 13px;
        }
        .suggestion-item:last-child { border-bottom: none; }
        .suggestion-item:hover { background: var(--bg-pill); }
    </style>
</head>
<body>

{% if user %}
<div class="topbar">
    <a href="{{ url_for('home') }}" class="brand"><i class="fa-solid fa-graduation-cap" style="color:#3b82f6;"></i> ZENITH App</a>
    <div class="top-icons">
        {% if is_admin %}
        <a href="{{ url_for('admin_panel') }}" title="Admin Panel" style="color:#ef4444;"><i class="fa-solid fa-shield-halved"></i></a>
        {% endif %}
        <a href="{{ url_for('logout') }}" title="Logout"><i class="fa-solid fa-right-from-bracket"></i></a>
    </div>
</div>
{% endif %}

<div class="container">
    {% with messages = get_flashed_messages() %}
      {% if messages %}
        {% for msg in messages %}
          <div class="flash">{{ msg }}</div>
        {% endfor %}
      {% endif %}
    {% endwith %}

    {{ content | safe }}
</div>

{% if user %}
<div class="bottom-nav">
    <a href="{{ url_for('home') }}" class="{{ 'active' if active_page == 'home' else '' }}">
        <i class="fa-solid fa-house"></i>
        <span>Feed</span>
    </a>
    <a href="{{ url_for('network') }}" class="{{ 'active' if active_page == 'network' else '' }}">
        <i class="fa-solid fa-user-group"></i>
        <span>Network</span>
    </a>
    <a href="{{ url_for('search') }}" class="{{ 'active' if active_page == 'search' else '' }}">
        <i class="fa-solid fa-magnifying-glass"></i>
        <span>Search</span>
    </a>
    <a href="{{ url_for('profile', username=user['username']) }}" class="{{ 'active' if active_page == 'profile' else '' }}">
        <i class="fa-solid fa-user"></i>
        <span>Profile</span>
    </a>
</div>
{% endif %}

</body>
</html>
"""


def render_page(content_html, user=None, active_page=""):
    return render_template_string(
        BASE_HTML,
        content=content_html,
        user=user,
        active_page=active_page,
        is_admin=is_sole_admin_user(user),
    )


@app.route("/")
def index():
    if session.get("user_id"):
        return redirect(url_for("home"))
    return redirect(url_for("login"))


@app.route("/register", methods=["GET", "POST"])
def register():
    if request.method == "POST":
        full_name = request.form.get("full_name", "").strip()
        email = request.form.get("email", "").strip().lower()
        username = request.form.get("username", "").strip().lower().replace(" ", "")
        password = request.form.get("password", "")
        course = request.form.get("course", "").strip()
        study_year = request.form.get("study_year", "").strip()
        skills = request.form.get("skills", "").strip()
        bio = request.form.get("bio", "").strip()

        if not full_name or not email or not username or not password:
            flash("Please fill in Name, Mail ID, Username, and Password.")
            return redirect(url_for("register"))

        if not bio:
            bio = " • ".join([p for p in [course, study_year] if p])

        admin_flag = (
            1
            if (username in SOLE_ADMIN_USERNAMES or email in SOLE_ADMIN_EMAILS)
            else 0
        )

        conn = get_db()
        try:
            cur = conn.execute(
                """
                INSERT INTO users (full_name, username, email, course, study_year, password_hash, bio, skills, is_admin)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    full_name,
                    username,
                    email,
                    course,
                    study_year,
                    generate_password_hash(password),
                    bio,
                    skills,
                    admin_flag,
                ),
            )
            conn.commit()
            session.clear()
            session["user_id"] = cur.lastrowid
            dsa_engine.reload_from_db()
            flash("Welcome to ZENITH App!")
            return redirect(url_for("home"))
        except sqlite3.IntegrityError:
            flash("Username or Mail ID already exists.")
        finally:
            conn.close()

    page_html = """
    <div style="margin-top: 24px;">
        <h1 style="text-align:center; font-size: 32px; font-weight: 900; letter-spacing: 1.5px; display:flex; align-items:center; justify-content:center; gap:10px;">
            <i class="fa-solid fa-graduation-cap" style="color:#3b82f6;"></i> ZENITH App
        </h1>
        <p style="text-align:center; color: var(--text-secondary); font-size: 13px; margin: 6px 0 20px;">
            Chanakya University Student Network — Projects, Ideas & Connections
        </p>
        <div class="card">
            <h3 style="margin-bottom: 14px;">Create Account</h3>
            <form method="POST">
                <label style="font-size:12px; color:var(--text-secondary);">Full Name *</label>
                <input type="text" name="full_name" placeholder="Enter your full name" required>

                <label style="font-size:12px; color:var(--text-secondary);">Username *</label>
                <input type="text" name="username" placeholder="Unique username" required>

                <label style="font-size:12px; color:var(--text-secondary);">Mail ID *</label>
                <input type="email" name="email" placeholder="yourname@chanakyauniversity.edu.in" required>

                <label style="font-size:12px; color:var(--text-secondary);">Password *</label>
                <input type="password" name="password" placeholder="Create password" required>

                <label style="font-size:12px; color:var(--text-secondary);">Programme / Course</label>
                <input type="text" name="course" placeholder="e.g., B.Tech CSE / AI & ML">

                <label style="font-size:12px; color:var(--text-secondary);">Year</label>
                <input type="text" name="study_year" placeholder="e.g., 3rd Year">

                <label style="font-size:12px; color:var(--text-secondary);">Short Bio</label>
                <input type="text" name="bio" placeholder="What are you building or researching?">

                <label style="font-size:12px; color:var(--text-secondary);">Skills (Comma separated)</label>
                <input type="text" name="skills" placeholder="e.g., Python, C++, Graphs, Machine Learning">

                <button type="submit" class="btn btn-blue btn-block" style="padding: 12px; margin-top: 6px;">Create Account</button>
            </form>
            <p style="text-align:center; margin-top: 14px; font-size: 13px; color: var(--text-secondary);">
                Already have an account? <a href="/login" style="color:#3b82f6; font-weight:600;">Sign In</a>
            </p>
        </div>
    </div>
    """
    return render_page(page_html)


@app.route("/login", methods=["GET", "POST"])
def login():
    if request.method == "POST":
        identifier = request.form.get("username_or_email", "").strip().lower()
        password = request.form.get("password", "")

        conn = get_db()
        try:
            user = conn.execute(
                "SELECT * FROM users WHERE LOWER(username) = ? OR LOWER(email) = ?",
                (identifier, identifier),
            ).fetchone()
        finally:
            conn.close()

        if user and check_password_hash(user["password_hash"], password):
            session.clear()
            session["user_id"] = user["id"]
            dsa_engine.reload_from_db()
            return redirect(url_for("home"))
        flash("Invalid Username/Email or Password.")

    page_html = """
    <div style="margin-top: 40px;">
        <h1 style="text-align:center; font-size: 32px; font-weight: 900; letter-spacing: 1.5px; display:flex; align-items:center; justify-content:center; gap:10px;">
            <i class="fa-solid fa-graduation-cap" style="color:#3b82f6;"></i> ZENITH App
        </h1>
        <p style="text-align:center; color: var(--text-secondary); font-size: 13px; margin: 6px 0 24px;">
            Chanakya University Student Network — Projects, Ideas & Connections
        </p>
        <div class="card">
            <h3 style="margin-bottom: 14px;">Sign In</h3>
            <form method="POST">
                <label style="font-size:12px; color:var(--text-secondary);">Username or Email</label>
                <input type="text" name="username_or_email" placeholder="Enter Username or Email" required>

                <label style="font-size:12px; color:var(--text-secondary);">Password</label>
                <input type="password" name="password" placeholder="Enter Password" required>

                <button type="submit" class="btn btn-blue btn-block" style="padding: 12px;">Sign In</button>
            </form>
            <div style="border-top: 1px solid var(--border-color); margin-top: 16px; padding-top: 14px; text-align:center;">
                <span style="font-size: 13px; color: var(--text-secondary);">New to Zenith?</span>
                <a href="/register" class="btn btn-outline btn-pill" style="margin-left: 8px;">Create Account</a>
            </div>
        </div>
    </div>
    """
    return render_page(page_html)


@app.route("/logout")
def logout():
    session.clear()
    return redirect(url_for("login"))


@app.route("/home", methods=["GET", "POST"])
def home():
    user = current_user()
    if not user:
        return redirect(url_for("login"))

    scope = request.args.get("scope", "network")

    conn = get_db()
    try:
        if request.method == "POST":
            content = request.form.get("content", "").strip()
            if content:
                conn.execute(
                    "INSERT INTO posts (user_id, content, created_at) VALUES (?, ?, ?)",
                    (
                        user["id"],
                        content,
                        datetime.now().strftime("%Y-%m-%d %H:%M"),
                    ),
                )
                conn.commit()
                dsa_engine.reload_from_db()
                flash("Post published!")
            return redirect(url_for("home", scope=scope))

        liked_post_ids = {
            r["post_id"]
            for r in conn.execute("SELECT post_id FROM post_likes WHERE user_id = ?", (user["id"],)).fetchall()
        }
    finally:
        conn.close()

    if scope == "all":
        all_posts = []
        for _, plist in dsa_engine.posts_by_user.items():
            all_posts.extend(plist)
        all_posts.sort(key=lambda x: x["id"], reverse=True)
        posts = all_posts
    else:
        posts = dsa_engine.build_connections_feed_heap(user["id"], include_self=True)

    posts_html_list = []
    for p in posts:
        p_id = p["id"]
        p_uname = esc(p["username"])
        p_dt = esc(p["created_at"])
        p_content = esc(p["content"])
        p_av = render_avatar(p["full_name"])
        is_liked = p_id in liked_post_ids

        liked_cls = "liked-red" if is_liked else ""
        heart_cls = "fa-solid fa-heart" if is_liked else "fa-regular fa-heart"
        can_del = (p["user_id"] == user["id"]) or is_sole_admin_user(user)
        del_btn = (
            f'<form method="POST" action="/post/{p_id}/delete" style="display:inline;"><button type="submit" class="btn-danger-text" title="Delete"><i class="fa-solid fa-trash"></i></button></form>'
            if can_del
            else ""
        )

        posts_html_list.append(
            f'<div class="card"><div class="post-header"><div class="post-user">{p_av}'
            f'<div><a href="/profile/{p_uname}" style="color:var(--text-primary); font-weight:700; text-decoration:none; font-size:14px;">@{p_uname}</a>'
            f'<div style="font-size:11px; color:var(--text-secondary);">{p_dt}</div></div></div>{del_btn}</div>'
            f'<p style="font-size:14px; line-height:1.5; white-space:pre-line;">{p_content}</p>'
            f'<div class="post-actions">'
            f'<a href="/like/{p_id}" class="action-btn {liked_cls}" title="Like"><i class="{heart_cls}"></i><span>{p["likes_count"]}</span></a></div></div>'
        )

    posts_html = (
        "".join(posts_html_list)
        if posts_html_list
        else '<div class="card" style="text-align:center; color:var(--text-secondary); padding:28px;">No posts in your connections feed yet. Connect with students in Network or publish a post!</div>'
    )

    net_btn_cls = "btn-blue" if scope != "all" else "btn-outline"
    all_btn_cls = "btn-blue" if scope == "all" else "btn-outline"

    page_html = (
        """
    <div class="card">
        <form method="POST">
            <textarea name="content" rows="3" placeholder="Share a project, technical idea, or update..." required></textarea>
            <button type="submit" class="btn btn-blue">Post</button>
        </form>
    </div>
    """
        + f'<div style="display:flex; gap:8px; margin-bottom:12px;">'
        + f'<a href="/home?scope=network" class="btn {net_btn_cls} btn-pill">Connections Feed (Heap)</a>'
        + f'<a href="/home?scope=all" class="btn {all_btn_cls} btn-pill">All Campus Posts</a></div>'
        + posts_html
    )
    return render_page(page_html, user=user, active_page="home")


@app.route("/like/<int:post_id>")
def like_post(post_id):
    user = current_user()
    if not user:
        return redirect(url_for("login"))
    conn = get_db()
    try:
        existing = conn.execute(
            "SELECT * FROM post_likes WHERE user_id = ? AND post_id = ?",
            (user["id"], post_id),
        ).fetchone()
        if existing:
            conn.execute(
                "DELETE FROM post_likes WHERE user_id = ? AND post_id = ?",
                (user["id"], post_id),
            )
            conn.execute(
                "UPDATE posts SET likes_count = MAX(0, likes_count - 1) WHERE id = ?",
                (post_id,),
            )
        else:
            conn.execute(
                "INSERT INTO post_likes (user_id, post_id) VALUES (?, ?)",
                (user["id"], post_id),
            )
            conn.execute(
                "UPDATE posts SET likes_count = likes_count + 1 WHERE id = ?",
                (post_id,),
            )
        conn.commit()
        dsa_engine.reload_from_db()
    finally:
        conn.close()
    return redirect(request.referrer or url_for("home"))


@app.route("/post/<int:post_id>/delete", methods=["POST"])
def delete_post(post_id):
    user = current_user()
    if not user:
        return redirect(url_for("login"))
    conn = get_db()
    try:
        post_row = conn.execute("SELECT * FROM posts WHERE id = ?", (post_id,)).fetchone()
        if not post_row:
            flash("Post already removed.")
            return redirect(request.referrer or url_for("home"))

        if post_row["user_id"] == user["id"] or is_sole_admin_user(user):
            conn.execute("DELETE FROM post_likes WHERE post_id = ?", (post_id,))
            conn.execute("DELETE FROM posts WHERE id = ?", (post_id,))
            conn.commit()
            dsa_engine.reload_from_db()
            flash("Post deleted.")
        else:
            flash("You can only delete your own posts.")
    finally:
        conn.close()
    return redirect(request.referrer or url_for("home"))


# ==============================================================================
# CONNECTIONS & GRAPH DSA VIEW (FIFO Queues, Connections, PYMK, BFS Degree/Path)
# ==============================================================================
@app.route("/network")
def network():
    user = current_user()
    if not user:
        return redirect(url_for("login"))

    uid = user["id"]
    incoming_ids = list(dsa_engine.incoming_queues.get(uid, deque()))
    outgoing_ids = list(dsa_engine.outgoing_queues.get(uid, deque()))
    connected_ids = sorted(dsa_engine.get_connections(uid))
    pymk_list = dsa_engine.people_you_may_know(uid, limit=10)
    notifications = dsa_engine.get_notifications(uid)

    notif_rows = "".join([
        f'<div class="list-row"><span style="font-size:13px;">{esc(n)}</span></div>'
        for n in notifications
    ])
    notif_html = (
        f'<div class="card"><h4 style="margin-bottom:6px;">Request Queue Notifications ({len(notifications)})</h4>{notif_rows}</div>'
        if notifications
        else ""
    )

    inc_rows = []
    for sid in incoming_ids:
        su = dsa_engine.users_by_id.get(sid)
        if not su:
            continue
        inc_rows.append(
            f'<div class="list-row">'
            f'<div style="display:flex; align-items:center; gap:10px;">{render_avatar(su["full_name"])}'
            f'<div><a href="/profile/{esc(su["username"])}" style="color:var(--text-primary); font-weight:700; text-decoration:none;">{esc(su["full_name"])}</a>'
            f'<div style="font-size:12px; color:var(--text-secondary);">@{esc(su["username"])} • {esc(su["course"])}</div></div></div>'
            f'<div style="display:flex; gap:6px;">'
            f'<a href="/connect/accept/{sid}" class="btn btn-blue" style="padding:6px 12px;">Accept</a>'
            f'<a href="/connect/reject/{sid}" class="btn btn-outline" style="padding:6px 12px;">Reject</a></div></div>'
        )
    inc_html = "".join(inc_rows) if inc_rows else '<p style="color:var(--text-secondary); font-size:13px;">No incoming connection requests.</p>'

    out_rows = []
    for rid in outgoing_ids:
        ru = dsa_engine.users_by_id.get(rid)
        if not ru:
            continue
        out_rows.append(
            f'<div class="list-row">'
            f'<div style="display:flex; align-items:center; gap:10px;">{render_avatar(ru["full_name"])}'
            f'<div><a href="/profile/{esc(ru["username"])}" style="color:var(--text-primary); font-weight:700; text-decoration:none;">{esc(ru["full_name"])}</a>'
            f'<div style="font-size:12px; color:var(--text-secondary);">@{esc(ru["username"])} • Pending in Queue</div></div></div>'
            f'<a href="/connect/cancel/{rid}" class="btn btn-outline" style="padding:6px 12px;">Cancel</a></div>'
        )
    out_html = "".join(out_rows) if out_rows else '<p style="color:var(--text-secondary); font-size:13px;">No sent pending requests.</p>'

    pymk_rows = []
    for item in pymk_list:
        cu = item["user"]
        cid = cu["id"]
        deg, _ = dsa_engine.bfs_degree_and_path(uid, cid)
        deg_str = dsa_engine.format_degree_label(deg)
        pymk_rows.append(
            f'<div class="list-row">'
            f'<div style="display:flex; align-items:center; gap:10px;">{render_avatar(cu["full_name"])}'
            f'<div><a href="/profile/{esc(cu["username"])}" style="color:var(--text-primary); font-weight:700; text-decoration:none;">{esc(cu["full_name"])}</a>'
            f'<div style="font-size:12px; color:var(--text-secondary);">@{esc(cu["username"])} • {item["mutual_count"]} mutual • Jaccard {item["jaccard"]} • {esc(deg_str)}</div></div></div>'
            f'<a href="/connect/send/{cid}" class="btn btn-blue" style="padding:6px 12px;">Connect</a></div>'
        )
    pymk_html = "".join(pymk_rows) if pymk_rows else '<p style="color:var(--text-secondary); font-size:13px;">No additional suggestions right now.</p>'

    conn_rows = []
    for cid in connected_ids:
        cu = dsa_engine.users_by_id.get(cid)
        if not cu:
            continue
        mut_cnt = len(dsa_engine.get_mutual_connections(uid, cid))
        conn_rows.append(
            f'<div class="list-row">'
            f'<div style="display:flex; align-items:center; gap:10px;">{render_avatar(cu["full_name"])}'
            f'<div><a href="/profile/{esc(cu["username"])}" style="color:var(--text-primary); font-weight:700; text-decoration:none;">{esc(cu["full_name"])}</a>'
            f'<div style="font-size:12px; color:var(--text-secondary);">@{esc(cu["username"])} • {mut_cnt} mutual connections</div></div></div>'
            f'<a href="/connect/remove/{cid}" class="btn btn-outline" style="padding:6px 12px;">Remove</a></div>'
        )
    conn_html = "".join(conn_rows) if conn_rows else '<p style="color:var(--text-secondary); font-size:13px;">You have no connections yet.</p>'

    page_html = (
        notif_html
        + f'<div class="card"><h3 style="margin-bottom:8px;">Incoming Requests Queue ({len(incoming_ids)})</h3>{inc_html}</div>'
        + f'<div class="card"><h3 style="margin-bottom:8px;">Sent Requests Queue ({len(outgoing_ids)})</h3>{out_html}</div>'
        + f'<div class="card"><h3 style="margin-bottom:4px;">People You May Know</h3>'
        + f'<p style="font-size:12px; color:var(--text-secondary); margin-bottom:8px;">Ranked by neighborhood Jaccard similarity & shared skills</p>{pymk_html}</div>'
        + f'<div class="card"><h3 style="margin-bottom:8px;">My Connections ({len(connected_ids)})</h3>{conn_html}</div>'
    )
    return render_page(page_html, user=user, active_page="network")


@app.route("/connect/send/<int:target_id>")
def send_connection_request(target_id):
    user = current_user()
    if not user:
        return redirect(url_for("login"))
    uid = user["id"]
    if uid == target_id or target_id not in dsa_engine.users_by_id:
        return redirect(request.referrer or url_for("network"))

    conn = get_db()
    try:
        already_conn = conn.execute(
            "SELECT 1 FROM connections WHERE (user_a_id = ? AND user_b_id = ?) OR (user_a_id = ? AND user_b_id = ?)",
            (uid, target_id, target_id, uid),
        ).fetchone()
        if already_conn:
            flash("Already connected.")
            return redirect(request.referrer or url_for("network"))

        reverse_req = conn.execute(
            "SELECT 1 FROM connection_requests WHERE sender_id = ? AND receiver_id = ?",
            (target_id, uid),
        ).fetchone()
        if reverse_req:
            conn.execute(
                "DELETE FROM connection_requests WHERE sender_id = ? AND receiver_id = ?",
                (target_id, uid),
            )
            conn.execute(
                "INSERT OR IGNORE INTO connections (user_a_id, user_b_id) VALUES (?, ?)",
                (min(uid, target_id), max(uid, target_id)),
            )
            conn.commit()
            dsa_engine.reload_from_db()
            flash("Connection accepted!")
            return redirect(request.referrer or url_for("network"))

        conn.execute(
            "INSERT OR IGNORE INTO connection_requests (sender_id, receiver_id) VALUES (?, ?)",
            (uid, target_id),
        )
        conn.commit()
        dsa_engine.reload_from_db()
        flash("Connection request queued.")
    finally:
        conn.close()
    return redirect(request.referrer or url_for("network"))


@app.route("/connect/accept/<int:sender_id>")
def accept_connection_request(sender_id):
    user = current_user()
    if not user:
        return redirect(url_for("login"))
    uid = user["id"]
    conn = get_db()
    try:
        conn.execute(
            "DELETE FROM connection_requests WHERE sender_id = ? AND receiver_id = ?",
            (sender_id, uid),
        )
        if sender_id != uid and sender_id in dsa_engine.users_by_id:
            conn.execute(
                "INSERT OR IGNORE INTO connections (user_a_id, user_b_id) VALUES (?, ?)",
                (min(uid, sender_id), max(uid, sender_id)),
            )
        conn.commit()
        dsa_engine.reload_from_db()
        flash("Connection request accepted.")
    finally:
        conn.close()
    return redirect(request.referrer or url_for("network"))


@app.route("/connect/reject/<int:sender_id>")
def reject_connection_request(sender_id):
    user = current_user()
    if not user:
        return redirect(url_for("login"))
    uid = user["id"]
    conn = get_db()
    try:
        conn.execute(
            "DELETE FROM connection_requests WHERE sender_id = ? AND receiver_id = ?",
            (sender_id, uid),
        )
        conn.commit()
        dsa_engine.reload_from_db()
        flash("Connection request rejected.")
    finally:
        conn.close()
    return redirect(request.referrer or url_for("network"))


@app.route("/connect/cancel/<int:receiver_id>")
def cancel_connection_request(receiver_id):
    user = current_user()
    if not user:
        return redirect(url_for("login"))
    uid = user["id"]
    conn = get_db()
    try:
        conn.execute(
            "DELETE FROM connection_requests WHERE sender_id = ? AND receiver_id = ?",
            (uid, receiver_id),
        )
        conn.commit()
        dsa_engine.reload_from_db()
        flash("Connection request cancelled.")
    finally:
        conn.close()
    return redirect(request.referrer or url_for("network"))


@app.route("/connect/remove/<int:other_id>")
def remove_connection(other_id):
    user = current_user()
    if not user:
        return redirect(url_for("login"))
    uid = user["id"]
    conn = get_db()
    try:
        conn.execute(
            "DELETE FROM connections WHERE (user_a_id = ? AND user_b_id = ?) OR (user_a_id = ? AND user_b_id = ?)",
            (uid, other_id, other_id, uid),
        )
        conn.commit()
        dsa_engine.reload_from_db()
        flash("Connection removed.")
    finally:
        conn.close()
    return redirect(request.referrer or url_for("network"))


# ==============================================================================
# SEARCH (Trie Prefix Suggestions + User & Post Search)
# ==============================================================================
@app.route("/api/search-suggestions")
def api_search_suggestions():
    if not session.get("user_id"):
        return jsonify([])
    q = request.args.get("q", "").strip()
    matches = dsa_engine.search_suggestions(q)[:8]
    return jsonify([
        {
            "username": u["username"],
            "full_name": u["full_name"],
            "course": u["course"] or "",
        }
        for u in matches
    ])


@app.route("/search")
def search():
    user = current_user()
    if not user:
        return redirect(url_for("login"))

    q = request.args.get("q", "").strip()
    matched_users = [u for u in dsa_engine.search_suggestions(q) if u["id"] != user["id"]] if q else []

    explore_posts = []
    for uid, plist in dsa_engine.posts_by_user.items():
        if uid == user["id"]:
            continue
        for p in plist:
            if not q or (q.lower() in (p.get("content") or "").lower() or q.lower() in (p.get("username") or "").lower()):
                explore_posts.append(p)
    explore_posts.sort(key=lambda x: x["id"], reverse=True)
    explore_posts = explore_posts[:30]

    matched_html = ""
    if q:
        m_arr = []
        for mu in matched_users:
            m_uname = esc(mu["username"])
            m_name = esc(mu["full_name"])
            deg, _ = dsa_engine.bfs_degree_and_path(user["id"], mu["id"])
            deg_lbl = esc(dsa_engine.format_degree_label(deg))
            m_arr.append(
                f'<a href="/profile/{m_uname}" class="list-row" style="text-decoration:none; color:var(--text-primary);">'
                f'<div style="display:flex; align-items:center; gap:10px;">{render_avatar(mu["full_name"])}'
                f'<div><div style="font-weight:700; font-size:14px;">{m_name}</div>'
                f'<div style="font-size:12px; color:var(--text-secondary);">@{m_uname} • {deg_lbl}</div></div></div></a>'
            )
        matched_html = (
            '<div class="card"><h4 style="margin-bottom:8px;">Matching Students</h4>'
            + ("".join(m_arr) if m_arr else '<p style="color:var(--text-secondary); font-size:13px;">No matching users found.</p>')
            + "</div>"
        )

    posts_list_arr = []
    for ep in explore_posts:
        ep_uname = esc(ep["username"])
        ep_content = esc(ep["content"])
        ep_dt = esc(ep["created_at"])
        ep_av = render_avatar(ep["full_name"])
        posts_list_arr.append(
            f'<div class="list-row" style="display:block;"><div style="display:flex; align-items:center; gap:10px; margin-bottom:6px;">{ep_av}'
            f'<div><a href="/profile/{ep_uname}" style="color:var(--text-primary); font-weight:700; text-decoration:none; font-size:13px;">@{ep_uname}</a>'
            f'<div style="font-size:11px; color:var(--text-secondary);">{ep_dt}</div></div></div>'
            f'<p style="font-size:13px; margin-top:4px; white-space:pre-line;">{ep_content}</p></div>'
        )
    posts_html = "".join(posts_list_arr) if posts_list_arr else '<p style="color:var(--text-secondary); font-size:13px;">No posts from other students yet.</p>'

    q_safe = esc(q)
    page_html = (
        '<div style="margin-bottom:14px;">'
        '<form method="GET" action="/search" style="display:flex; gap:8px;">'
        f'<input type="text" id="liveSearchInput" name="q" value="{q_safe}" placeholder="Search by name, username, skill, or post..." style="margin-bottom:0;" autocomplete="off">'
        '<button type="submit" class="btn btn-blue"><i class="fa-solid fa-magnifying-glass"></i></button></form>'
        '<div id="trieSuggestionsBox" class="suggestion-box" style="display:none;"></div></div>'
        + matched_html
        + f'<div class="card"><h3 style="margin-bottom:8px;">Posts & Ideas</h3>{posts_html}</div>'
        + """
        <script>
        const searchInp = document.getElementById("liveSearchInput");
        const sugBox = document.getElementById("trieSuggestionsBox");
        if (searchInp && sugBox) {
            searchInp.addEventListener("input", async function() {
                const val = this.value.trim();
                if (!val) {
                    sugBox.style.display = "none";
                    sugBox.innerHTML = "";
                    return;
                }
                const resp = await fetch(`/api/search-suggestions?q=${encodeURIComponent(val)}`);
                const items = await resp.json();
                if (!items.length) {
                    sugBox.style.display = "none";
                    return;
                }
                sugBox.innerHTML = items.map(u =>
                    `<a href="/profile/${encodeURIComponent(u.username)}" class="suggestion-item">` +
                    `<div><strong>${u.full_name}</strong> <span style="color:var(--text-secondary);">@${u.username}</span></div>` +
                    `<span style="font-size:11px; color:#3b82f6;">${u.course}</span></a>`
                ).join("");
                sugBox.style.display = "block";
            });
        }
        </script>
        """
    )
    return render_page(page_html, user=user, active_page="search")


# ==============================================================================
# PROFILE (BFS Degree, Shortest Chain, Mutual Connections, Edit Profile)
# ==============================================================================
@app.route("/profile/<username>", methods=["GET", "POST"])
def profile(username):
    user = current_user()
    if not user:
        return redirect(url_for("login"))

    target_id = dsa_engine.users_by_username.get(username.lower())
    if not target_id:
        flash("User not found.")
        return redirect(url_for("home"))

    conn = get_db()
    try:
        target = conn.execute("SELECT * FROM users WHERE id = ?", (target_id,)).fetchone()
        if not target:
            flash("User not found.")
            return redirect(url_for("home"))

        if request.method == "POST" and target["id"] == user["id"]:
            full_name = request.form.get("full_name", "").strip()
            bio = request.form.get("bio", "").strip()
            course = request.form.get("course", "").strip()
            study_year = request.form.get("study_year", "").strip()
            skills = request.form.get("skills", "").strip()

            if full_name:
                conn.execute(
                    "UPDATE users SET full_name = ?, bio = ?, course = ?, study_year = ?, skills = ? WHERE id = ?",
                    (full_name, bio, course, study_year, skills, user["id"]),
                )
                conn.commit()
                dsa_engine.reload_from_db()
                flash("Profile updated!")
            return redirect(url_for("profile", username=username))

        liked_post_ids = {
            r["post_id"]
            for r in conn.execute("SELECT post_id FROM post_likes WHERE user_id = ?", (user["id"],)).fetchall()
        }
    finally:
        conn.close()

    posts = dsa_engine.posts_by_user.get(target["id"], [])
    connections_cnt = len(dsa_engine.get_connections(target["id"]))
    is_own = target["id"] == user["id"]
    is_connected = target["id"] in dsa_engine.get_connections(user["id"])
    req_sent = target["id"] in dsa_engine.pending_out.get(user["id"], set())
    req_received = target["id"] in dsa_engine.pending_in.get(user["id"], set())

    degree, shortest_path = dsa_engine.bfs_degree_and_path(user["id"], target["id"])
    degree_label = dsa_engine.format_degree_label(degree)
    mutual_users = [] if is_own else dsa_engine.get_mutual_connections(user["id"], target["id"])

    t_uname = esc(target["username"])
    t_name = esc(target["full_name"])
    t_bio = esc(target["bio"])
    t_course = esc(target["course"])
    t_year = esc(target["study_year"])
    t_skills = esc(target["skills"])
    t_id = target["id"]
    t_av_lg = render_avatar(target["full_name"], size="lg")

    if is_own:
        action_buttons = '<button onclick="document.getElementById(\'editProfileModal\').style.display=\'flex\'" class="btn btn-outline" style="flex:1;">Edit Profile</button>'
    elif is_connected:
        action_buttons = (
            f'<span class="badge badge-green" style="padding:9px 14px; margin-bottom:0;">Connected</span>'
            f'<a href="/connect/remove/{t_id}" class="btn btn-outline">Remove Connection</a>'
        )
    elif req_sent:
        action_buttons = f'<a href="/connect/cancel/{t_id}" class="btn btn-outline" style="flex:1;">Cancel Request</a>'
    elif req_received:
        action_buttons = (
            f'<a href="/connect/accept/{t_id}" class="btn btn-blue" style="flex:1;">Accept Request</a>'
            f'<a href="/connect/reject/{t_id}" class="btn btn-outline" style="flex:1;">Reject</a>'
        )
    else:
        action_buttons = f'<a href="/connect/send/{t_id}" class="btn btn-blue" style="flex:1;">Send Connection Request</a>'

    path_html = ""
    if not is_own:
        chain_str = " → ".join([f"@{esc(node['username'])}" for node in shortest_path]) if shortest_path else "No path"
        mutual_str = ", ".join([f"@{esc(m['username'])}" for m in mutual_users]) if mutual_users else "None"
        path_html = (
            f'<div style="background:var(--bg-pill); border:1px solid var(--border-color); border-radius:10px; padding:10px 12px; margin-bottom:14px; font-size:12px;">'
            f'<div><strong>Connection Degree:</strong> <span class="badge" style="margin-bottom:0;">{esc(degree_label)}</span></div>'
            f'<div style="margin-top:6px;"><strong>Shortest Chain (BFS):</strong> {chain_str}</div>'
            f'<div style="margin-top:6px; color:var(--text-secondary);"><strong>Mutual Connections ({len(mutual_users)}):</strong> {mutual_str}</div></div>'
        )

    p_arr = []
    for p in posts:
        p_id = p["id"]
        p_dt = esc(p["created_at"])
        p_cont = esc(p["content"])
        is_liked = p_id in liked_post_ids
        liked_cls = "liked-red" if is_liked else ""
        heart_cls = "fa-solid fa-heart" if is_liked else "fa-regular fa-heart"
        own_controls = (
            f'<form method="POST" action="/post/{p_id}/delete" style="display:inline;"><button type="submit" class="btn-danger-text" title="Delete"><i class="fa-solid fa-trash"></i></button></form>'
            if (is_own or is_sole_admin_user(user))
            else ""
        )
        p_arr.append(
            f'<div class="card"><div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:6px;">'
            f'<span style="font-size:11px; color:var(--text-secondary);">{p_dt}</span>{own_controls}</div>'
            f'<p style="font-size:14px; white-space:pre-line;">{p_cont}</p>'
            f'<div class="post-actions"><a href="/like/{p_id}" class="action-btn {liked_cls}"><i class="{heart_cls}"></i><span>{p["likes_count"]}</span></a></div></div>'
        )
    posts_html = "".join(p_arr) if p_arr else '<div class="card" style="text-align:center; color:var(--text-secondary); padding:28px;">No posts yet.</div>'

    edu_parts = [x for x in [t_course, t_year] if x]
    edu_line = (
        f'<div style="font-size:12px; color:var(--text-secondary); margin-top:2px;"><i class="fa-solid fa-graduation-cap"></i> {" • ".join(edu_parts)}</div>'
        if edu_parts
        else ""
    )
    skills_line = f'<div style="font-size:12px; color:#3b82f6; margin-top:4px;">Skills: {t_skills}</div>' if target["skills"] else ""

    page_html = (
        '<div class="card">'
        f'<div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:14px;"><h3>@{t_uname}</h3></div>'
        f'<div style="display:flex; align-items:center; gap:18px; margin-bottom:14px;">{t_av_lg}'
        '<div style="display:flex; flex:1; justify-content:space-around; text-align:center;">'
        f'<div><div style="font-weight:700; font-size:18px;">{len(posts)}</div><div style="font-size:12px; color:var(--text-secondary);">Posts</div></div>'
        f'<div><div style="font-weight:700; font-size:18px;">{connections_cnt}</div><div style="font-size:12px; color:var(--text-secondary);">Connections</div></div></div></div>'
        f'<div style="margin-bottom:14px;"><div style="font-weight:700; font-size:15px;">{t_name}</div>'
        f'{edu_line}<div style="font-size:13px; color:var(--text-secondary); margin-top:4px;">{t_bio}</div>{skills_line}</div>'
        f'{path_html}'
        f'<div style="display:flex; gap:8px; flex-wrap:wrap;">{action_buttons}</div></div>'
        '<h4 style="margin-bottom:10px; color:var(--text-secondary); font-size:13px;">POSTS</h4>'
        + posts_html
        + '<div id="editProfileModal" class="modal"><div class="modal-content">'
        '<div style="display:flex; justify-content:space-between; align-items:center; margin-bottom:12px;"><h3>Edit Profile</h3>'
        '<button onclick="document.getElementById(\'editProfileModal\').style.display=\'none\'" style="background:none; border:none; color:var(--text-primary); font-size:22px; cursor:pointer;">&times;</button></div>'
        '<form method="POST">'
        f'<label style="font-size:12px; color:var(--text-secondary);">Full Name</label><input type="text" name="full_name" value="{t_name}" required>'
        f'<label style="font-size:12px; color:var(--text-secondary);">Programme / Course</label><input type="text" name="course" value="{t_course}">'
        f'<label style="font-size:12px; color:var(--text-secondary);">Year</label><input type="text" name="study_year" value="{t_year}">'
        f'<label style="font-size:12px; color:var(--text-secondary);">Short Bio</label><input type="text" name="bio" value="{t_bio}">'
        f'<label style="font-size:12px; color:var(--text-secondary);">Skills (Comma separated)</label><input type="text" name="skills" value="{t_skills}">'
        '<button type="submit" class="btn btn-blue btn-block">Save Profile</button></form></div></div>'
    )
    return render_page(page_html, user=user, active_page="profile")


# ==============================================================================
# ADMIN PANEL
# ==============================================================================
@app.route("/admin", methods=["GET", "POST"])
def admin_panel():
    user = current_user()
    if not user or not is_sole_admin_user(user):
        flash("Admin access required.")
        return redirect(url_for("home"))

    conn = get_db()
    try:
        if request.method == "POST":
            action = request.form.get("action")
            if action == "del_user":
                uid = request.form.get("uid")
                if str(uid) != str(user["id"]):
                    conn.execute("DELETE FROM users WHERE id = ?", (uid,))
                    conn.execute("DELETE FROM connections WHERE user_a_id = ? OR user_b_id = ?", (uid, uid))
                    conn.execute("DELETE FROM connection_requests WHERE sender_id = ? OR receiver_id = ?", (uid, uid))
                    conn.execute("DELETE FROM posts WHERE user_id = ?", (uid,))
                    conn.commit()
                    dsa_engine.reload_from_db()
                    flash("User removed.")
            elif action == "del_post":
                pid = request.form.get("post_id")
                conn.execute("DELETE FROM post_likes WHERE post_id = ?", (pid,))
                conn.execute("DELETE FROM posts WHERE id = ?", (pid,))
                conn.commit()
                dsa_engine.reload_from_db()
                flash("Post removed.")

        users_rows = conn.execute(
            "SELECT id, full_name, username, email, course, study_year FROM users ORDER BY id DESC"
        ).fetchall()
        posts_rows = conn.execute(
            """
            SELECT posts.id, posts.content, posts.created_at, users.username
            FROM posts JOIN users ON posts.user_id = users.id
            ORDER BY posts.id DESC
            """
        ).fetchall()
        edges_cnt = conn.execute("SELECT COUNT(*) as c FROM connections").fetchone()["c"]
    finally:
        conn.close()

    u_arr = []
    for u in users_rows:
        u_id = u["id"]
        u_name = esc(u["full_name"])
        u_uname = esc(u["username"])
        u_email = esc(u["email"])
        u_course = esc(u["course"])
        right_badge = (
            '<span class="badge badge-green">Admin</span>'
            if u_id == user["id"]
            else f'<form method="POST" style="display:inline;"><input type="hidden" name="action" value="del_user"><input type="hidden" name="uid" value="{u_id}"><button type="submit" class="btn-danger-text"><i class="fa-solid fa-trash"></i></button></form>'
        )
        u_arr.append(
            f'<div class="list-row">'
            f'<div><strong>{u_name}</strong> (@{u_uname})<div style="font-size:12px; color:var(--text-secondary);">{u_email} • {u_course}</div></div>{right_badge}</div>'
        )
    u_html = "".join(u_arr)

    p_arr = [
        f'<div class="list-row">'
        f'<div><strong>@{esc(p["username"])}</strong> <span style="font-size:11px; color:var(--text-secondary);">({esc(p["created_at"])})</span><div style="font-size:13px; margin-top:2px;">{esc(p["content"])}</div></div>'
        f'<form method="POST" style="display:inline;"><input type="hidden" name="action" value="del_post"><input type="hidden" name="post_id" value="{p["id"]}"><button type="submit" class="btn-danger-text"><i class="fa-solid fa-trash"></i></button></form></div>'
        for p in posts_rows
    ]
    p_html = "".join(p_arr) if p_arr else '<p style="color:var(--text-secondary); font-size:13px;">No posts.</p>'

    page_html = (
        '<div class="card"><h3 style="margin-bottom:10px;">Admin Panel</h3>'
        '<div style="display:flex; justify-content:space-around; text-align:center;">'
        f'<div><strong>{len(users_rows)}</strong><div style="font-size:12px; color:var(--text-secondary);">Users</div></div>'
        f'<div><strong>{len(posts_rows)}</strong><div style="font-size:12px; color:var(--text-secondary);">Posts</div></div>'
        f'<div><strong>{edges_cnt}</strong><div style="font-size:12px; color:var(--text-secondary);">Connections</div></div></div></div>'
        f'<div class="card"><h4 style="margin-bottom:8px;">All Accounts</h4>{u_html}</div>'
        f'<div class="card"><h4 style="margin-bottom:8px;">All Posts</h4>{p_html}</div>'
    )
    return render_page(page_html, user=user, active_page="home")


def run_dsa_console_demo():
    """Demonstrates that SocialGraphDSA operates independently of the web UI."""
    dsa_engine.reload_from_db()
    print(f"Loaded users: {len(dsa_engine.users_by_id)}")
    for uid, u in dsa_engine.users_by_id.items():
        conns = sorted(dsa_engine.get_connections(uid))
        print(f" - @{u['username']} (id={uid}): connections={conns}, queue_in={list(dsa_engine.incoming_queues.get(uid, []))}")


if __name__ == "__main__":
    app.run(debug=True)