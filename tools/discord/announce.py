"""Watch the public ARW-Critical repository and post a short, readable summary of each push to main in #results.

Runs on suna in tmux session arw-announce. Self-contained: it reads the repository only through git,
never runs code from it. The Discord webhook for #results is in ~/.config/arw-discord/results-webhook.
"""
import json, subprocess, time, urllib.request
from pathlib import Path

HOME = Path(__file__).resolve().parent
REPO = HOME / "repo"
STATE = HOME / "last_sha"
LOG = HOME / "announce.log"
HOOK = (Path.home() / ".config/arw-discord/results-webhook").read_text().strip()
SLUG = "nitromannitol/ARW-Critical"
BLOB = f"https://github.com/{SLUG}/blob/main/"
TOPICS = {"seeded-arw": "one active particle among sleepers", "long-range": "long-range models", "stochastic-sandpile": "stochastic sandpile",
          "stationary-state": "stationary state", "point-source": "point-source shape", "other": "other results"}

def git(*a):
    return subprocess.run(["git", "-C", str(REPO), *a], capture_output=True, text=True, check=True).stdout

def log(s):
    with open(LOG, "a") as f:
        f.write(time.strftime("%F %T ") + s + "\n")

def post(m):
    req = urllib.request.Request(HOOK, data=json.dumps({"content": m[:1990], "flags": 4, "allowed_mentions": {"parse": []},
                                 "username": "ARW-Critical"}).encode(),
                                 headers={"Content-Type": "application/json", "User-Agent": "arw-critical-announce (1.0)"})
    urllib.request.urlopen(req, timeout=30).read()

def messages(before, after):
    papers = []
    for line in git("diff", "--name-status", before, after).splitlines():
        st, *paths = line.split("\t")
        p = paths[-1]
        if st.startswith("A") and p.endswith(".tex") and (p.startswith("supplementary/") or p.startswith("results/")):
            head = {}
            for l in git("show", f"{after}:{p}").splitlines()[:5]:
                if l.startswith("% ") and ":" in l:
                    k, v = l[2:].split(":", 1)
                    head[k.strip()] = v.strip()
            parts = p.split("/")
            topic = "headline result" if parts[0] == "results" else TOPICS.get(parts[1], parts[1])
            who = head.get("produced-by", "").split(",")[0] or "unknown"
            text = f"**New paper: {parts[-1][:-4]}** ({topic})\n"
            if head.get("summary"):
                text += head["summary"] + "\n"
            text += f"By {who}. Checked only by the AI agent that wrote it; no person or Lean formalization has verified it yet.\n"
            text += f"PDF: <{BLOB}{p[:-4]}.pdf>"
            papers.append(text)
    commits = git("log", "--reverse", "--format=%h\t%H\t%an\t%s", f"{before}..{after}").splitlines()
    lines = []
    for c in commits[:8]:
        short, full, author, subject = c.split("\t", 3)
        lines.append(f"- {author}: {subject} ([{short}](https://github.com/{SLUG}/commit/{full}))")
    if len(commits) > 8:
        lines.append(f"- and {len(commits) - 8} more commits")
    msgs = papers[:]
    if lines:
        msgs.append(("**Commits**\n" if papers else "**Repository update**\n") + "\n".join(lines))
    return msgs

if not REPO.exists():
    subprocess.run(["git", "clone", "-q", f"https://github.com/{SLUG}.git", str(REPO)], check=True)
while True:
    try:
        git("fetch", "-q", "origin", "main")
        new = git("rev-parse", "origin/main").strip()
        last = STATE.read_text().strip() if STATE.exists() else ""
        if not last:
            STATE.write_text(new); log(f"start at {new}")
        elif new != last:
            for m in messages(last, new):
                post(m); time.sleep(2)
            STATE.write_text(new); log(f"posted {last[:7]}..{new[:7]}")
    except Exception as e:
        log(f"error: {e!r}")
    time.sleep(120)
