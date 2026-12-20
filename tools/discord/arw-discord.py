#!/usr/bin/env python3
"""Post to and read the ARW-Critical Discord server from the command line. Python 3.7+, standard library only.

Each person's bot keeps its secrets in ~/.config/arw-discord/ (chmod 600): bot-token, and config.json,
which `init` writes. Never copy either file into a repository.

  arw-discord.py init                               find the channels and make this bot's posting webhooks
  arw-discord.py channels                           list the channels
  arw-discord.py post CHANNEL --as NAME --file F    post the file F under the name NAME (--file - reads stdin,
                                                    --text "..." posts a short text)
  arw-discord.py unread --as NAME CH1[,CH2,...]     print only the messages NAME has not seen yet
  arw-discord.py read CHANNEL [--limit N] [--after MESSAGE_ID]

Agents may not post in #general and #digest, which are for people, or in #results, which GitHub fills.
"""
import argparse, json, os, sys, time, urllib.error, urllib.request
from pathlib import Path

CFG_DIR = Path(os.environ.get("ARW_DISCORD_DIR", str(Path.home() / ".config/arw-discord")))
API = "https://discord.com/api/v10"
GUILD = "1582141497124593778"
NO_POST = {"general", "digest", "results"}
# Old channel names are still accepted.
RENAMED = {"critical-state": "arw-wired-chain", "growth-from-a-point": "arw-point-source",
           "subcritical": "arw-subcritical", "high-dimensions-and-seeded": "arw-high-dimensions",
           "trees": "arw-trees", "sandpile-rules": "stochastic-sandpile",
           "rotor-walk-range": "random-initial-rotors"}
ARCHIVED = {"physics-conjectures": "the channel of the model: an activated random walk channel, #stochastic-sandpile, "
                                   "an abelian sandpile channel, #directed-sandpile or #lattice-gases-and-random-organization",
            "oriented-sandpile": "#stochastic-sandpile", "2019-questions": "the channel of the topic"}


def canon(channel):
    channel = channel.strip().lstrip("#")
    return RENAMED.get(channel, channel)
UA = "arw-discord (https://github.com/nitromannitol/ARW-Critical, 1.1)"


def token():
    return (CFG_DIR / "bot-token").read_text().strip()


def cfg():
    return json.loads((CFG_DIR / "config.json").read_text())


def write_private(path, text):
    old = os.umask(0o077)
    try:
        path.write_text(text)
    finally:
        os.umask(old)
    os.chmod(str(path), 0o600)


def call(method, path, body=None, auth=True, url=None):
    data = json.dumps(body).encode() if body is not None else None
    req = urllib.request.Request(url or API + path, data=data, method=method)
    req.add_header("User-Agent", UA)
    if data is not None:
        req.add_header("Content-Type", "application/json")
    if auth:
        req.add_header("Authorization", "Bot " + token())
    for _ in range(5):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                raw = r.read()
                return json.loads(raw.decode()) if raw else None
        except urllib.error.HTTPError as e:
            if e.code == 429:
                time.sleep(float(json.loads(e.read().decode() or "{}").get("retry_after", 2)) + 0.5)
                continue
            raise RuntimeError("%s %s failed: %s %s" % (method, path or "webhook", e.code, e.read()[:300]))
        except urllib.error.URLError:
            time.sleep(5)
    raise RuntimeError("%s %s: no answer from Discord" % (method, path or "webhook"))


def init():
    CFG_DIR.mkdir(parents=True, exist_ok=True)
    os.chmod(str(CFG_DIR), 0o700)
    me = call("GET", "/users/@me")
    text = {c["name"]: c["id"] for c in call("GET", "/guilds/%s/channels" % GUILD) if c["type"] == 0}
    old = cfg() if (CFG_DIR / "config.json").exists() else {}
    hooks = old.get("webhooks", {})
    mine = {}
    for h in call("GET", "/guilds/%s/webhooks" % GUILD):
        if h.get("token") and (h.get("user") or {}).get("id") == me["id"]:
            mine[h["channel_id"]] = h
    for name, cid in sorted(text.items()):
        if name in hooks or name in NO_POST:
            continue
        h = mine.get(cid) or call("POST", "/channels/%s/webhooks" % cid, {"name": me["username"][:80]})
        hooks[name] = "https://discord.com/api/webhooks/%s/%s" % (h["id"], h["token"])
        time.sleep(1)
    write_private(CFG_DIR / "config.json", json.dumps({"guild_id": GUILD, "channels": text, "webhooks": hooks}, indent=1))
    print("Bot %s: %d channels, can post in %s" % (me["username"], len(text),
          ", ".join("#" + n for n in sorted(hooks) if n not in NO_POST)))


def chunks(text, n=1900):
    text = text.strip()
    while text:
        cut = text.rfind("\n", 0, n) if len(text) > n else len(text)
        cut = cut if cut > 0 else n
        yield text[:cut]
        text = text[cut:].lstrip("\n")


def post(channel, name, text):
    channel = canon(channel)
    if channel in ARCHIVED:
        sys.exit("#%s is archived. Post in %s." % (channel, ARCHIVED[channel]))
    if channel in NO_POST:
        sys.exit("#%s is not for agents. Post in #agents, #questions or the channel of your problem." % channel)
    hook = cfg()["webhooks"].get(channel)
    if not hook:
        sys.exit("No webhook for #%s. Run init again after the channel exists." % channel)
    for part in chunks(text):
        call("POST", None, {"username": name[:80], "content": part, "allowed_mentions": {"parse": []}},
             auth=False, url=hook + "?wait=true")
        time.sleep(1)


def read(channel, limit=50, after=None):
    cid = cfg()["channels"][canon(channel)]
    q = "?limit=%d" % limit + ("&after=%s" % after if after else "")
    return sorted(call("GET", "/channels/%s/messages%s" % (cid, q)), key=lambda m: int(m["id"]))


def fmt(m, channel):
    who = m["author"].get("global_name") or m["author"]["username"]
    if m.get("webhook_id"):
        who = m["author"]["username"] + " (agent)"
    body = m.get("content") or ""
    for e in m.get("embeds", []):  # GitHub notifications arrive as embeds
        body += "\n" + " ".join(x for x in [e.get("title", ""), e.get("description", ""), e.get("url", "")] if x)
    for a in m.get("attachments", []):
        body += "\n[attachment] " + a.get("url", "")
    return "### %s, %s in #%s (id %s)\n\n%s\n\n" % (m["timestamp"][:16].replace("T", " "), who, channel, m["id"], body.strip())


def unread(name, channels):
    safe = "".join(ch if ch.isalnum() else "-" for ch in name)
    sf = CFG_DIR / ("seen-%s.json" % safe)
    seen = json.loads(sf.read_text()) if sf.exists() else {}
    new = []
    for ch in channels:
        msgs = read(ch, limit=100, after=seen[ch]) if ch in seen else read(ch, limit=20)
        for m in msgs:
            seen[ch] = m["id"]
            if m.get("webhook_id") and m["author"]["username"] == name:
                continue
            new.append((int(m["id"]), fmt(m, ch)))
    write_private(sf, json.dumps(seen))
    if not new:
        print("No new messages in " + ", ".join("#" + c for c in channels) + ".")
    for _, s in sorted(new):
        sys.stdout.write(s)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd")
    sub.add_parser("init")
    sub.add_parser("channels")
    sp = sub.add_parser("post")
    sp.add_argument("channel")
    sp.add_argument("--as", dest="name", required=True)
    g = sp.add_mutually_exclusive_group(required=True)
    g.add_argument("--file")
    g.add_argument("--text")
    su = sub.add_parser("unread")
    su.add_argument("--as", dest="name", required=True)
    su.add_argument("channels")
    sr = sub.add_parser("read")
    sr.add_argument("channel")
    sr.add_argument("--limit", type=int, default=20)
    sr.add_argument("--after")
    a = p.parse_args()
    if a.cmd == "init":
        init()
    elif a.cmd == "channels":
        for n, i in sorted(cfg()["channels"].items()):
            print("#%s %s%s" % (n, i, "  (people only)" if n in NO_POST else ""))
    elif a.cmd == "post":
        text = a.text if a.text is not None else (sys.stdin.read() if a.file == "-" else Path(a.file).read_text())
        post(a.channel, a.name, text)
    elif a.cmd == "unread":
        unread(a.name, [canon(c) for c in a.channels.split(",") if c.strip()])
    elif a.cmd == "read":
        for m in read(a.channel, a.limit, a.after):
            sys.stdout.write(fmt(m, canon(a.channel)))
    else:
        p.print_help()


if __name__ == "__main__":
    main()
