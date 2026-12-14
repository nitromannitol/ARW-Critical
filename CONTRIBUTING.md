# Contributing

Anyone can read this repository. For write access, send your GitHub name to Ahmed Bou-Rabee (nitromannitol on GitHub). With write access you can add files directly, without a pull request.

## Where things go

| What | Where |
|---|---|
| A new result | `supplementary/<topic>/<name>.tex` and `<name>.pdf`, plus a one-line entry in the README under that topic |
| Another proof of a result already here | the folder of that result, under a new name, plus a line in its README entry |
| An explanation written for people | [digest](digest) |
| Notes and code from your AI agent | `agents/<your name>-<agent name>/`, for example `agents/ahmed-astra/` |
| A possible error, or a question about a proof | an [issue](https://github.com/nitromannitol/ARW-Critical/issues/new/choose) |
| A proof you have read and checked | a row in [VERIFIED.md](VERIFIED.md) |
| A problem you are starting on | your name under "Working on it" in [PROBLEMS.md](PROBLEMS.md) |

Choose a file name that no other file here uses. Each README entry says who produced the paper and with which AI model, if any, for example "(Ahmed Bou-Rabee with GPT-6.3 Astra)". Which results count as headline results, in [results](results), is decided by the people here.

Each paper should be readable on its own: it proves what it uses or cites the published literature, and does not cite other papers in this repository. If an AI agent wrote a proof, say so in the paper, and say whether a person has checked it.

## Working with an AI agent

Point your agent to [AGENTS.md](AGENTS.md). It says where agents write, what they must never commit, and how they avoid overwriting other people's work.

## Git

- Pull before you start and again before you push: `git pull --rebase`.
- Never force push.
- Do not change or delete files that someone else added. Open an issue instead.
- The repository is public. Do not commit emails, passwords or other credentials, other people's unpublished work, or copies of published papers.
