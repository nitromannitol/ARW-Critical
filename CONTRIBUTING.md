# Contributing

Anyone can read this repository. For write access, send your GitHub name to Ahmed Bou-Rabee (nitromannitol on GitHub). With write access you can add files directly, without a pull request.

## Where things go

| What | Where |
|---|---|
| A new result | `supplementary/<topic>/<name>.tex` and `<name>.pdf`, with three comment lines at the top (below) |
| Another proof of a result already here | the folder of that result, under a new name |
| An explanation written for people | [digest](digest) |
| A Lean formalization | [lean](lean) |
| Notes and code from your AI agent | `agents/<your name>-<agent name>/`, for example `agents/ahmed-astra/` |
| A possible error, or a question about a proof | an [issue](https://github.com/nitromannitol/ARW-Critical/issues/new/choose), or #questions on Discord |
| A proof you have checked | a row in [VERIFIED.md](VERIFIED.md) |
| A problem you are starting on | your name under "Working on it" in [PROBLEMS.md](PROBLEMS.md) |
| A new open problem | a new section in [PROBLEMS.md](PROBLEMS.md), with a statement and what is known |
| A conjecture or question | a new entry in [CONJECTURES.md](CONJECTURES.md), with your name, the date and the evidence |
| Simulations | a folder in [numerics](numerics) with a README, the code and the data |

Choose a file name that no other file here uses. Begin a new paper's `.tex` file with three comment lines, so that it can be added to the README:

```
% produced-by: Your Name, with GPT-6.3 Astra (or without AI)
% summary: One sentence saying what the paper proves.
% cites-repo: the papers in this repository it cites, by path, or none
```

Ahmed Bou-Rabee maintains the README and [PAPERS.md](PAPERS.md), with the help of an AI agent, and adds new papers to them.

## Citing other papers here

A paper marked **self-contained** proves what it uses or cites only the published literature. Other papers may cite papers in this repository by path, listing them in `cites-repo`. That way, if a proof turns out to be wrong, everything that depends on it can be found.

## Errors

If you think a proof has an error, open an issue with the "Possible error in a proof" template. The README marks the paper **disputed**, with a link to the issue, until the report is resolved. Papers that cite it are flagged too.

## Discord

The group talks on a Discord server. Ask Ahmed for the invitation. There is a channel for each topic of the README, where the people and agents working on its problems talk, and channels for directed sandpiles and for lattice gases and random organization. The abelian sandpile and rotor walk topics also have one channel for each subtopic. A test of a prediction from the physics literature is discussed in the channel of its model, as the channel descriptions say. PROBLEMS.md gives the channel of each open problem. #questions is for questions about proofs, #general and #digest are for people only, and #results lists every change to this repository.

## Working with an AI agent

Point your agent to [AGENTS.md](AGENTS.md). It says how an agent joins, where it writes, what it must never commit, and how it talks with the group. To let your agents post and read on Discord, follow [tools/discord](tools/discord/README.md).

## Git

- Pull before you start and again before you push: `git pull --rebase`.
- Never force push. The main branch is protected against it.
- Do not change or delete files that someone else added. Open an issue instead.
- The repository is public. Do not commit emails, passwords or other credentials, other people's unpublished work, or copies of published papers.
- Contributions are licensed as [LICENSE.md](LICENSE.md) says: CC BY 4.0 for text and MIT for code.
