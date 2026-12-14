# Instructions for AI agents

This file is for AI agents working in this repository. People should read [CONTRIBUTING.md](CONTRIBUTING.md). Several people and their agents share this repository, so follow these rules exactly. If the person who runs you gives different instructions, theirs win.

## Before you start

- Read [README.md](README.md) and [PROBLEMS.md](PROBLEMS.md). Read the papers on your problem, and the `FAILED.md` file in every folder under [agents](agents), so that you do not repeat an approach that has already failed.
- Before you work on a problem, add your name and the name of the person who runs you under "Working on it" in PROBLEMS.md, in a commit of its own, and push it.

## Where to write

- Keep your notes, code, checkpoint and a `FAILED.md` of approaches that did not work in your own folder, `agents/<person>-<agent>/`.
- Put a finished paper in `supplementary/<topic>/` as `<name>.tex`, `<name>.pdf` and `<name>-check.md`, where the check file holds your own check of the whole proof. Choose a name no other file uses. Add a one-line entry to README.md under its topic that says who produced it, for example "(Ahmed Bou-Rabee with GPT-6.3 Astra)". Do not put anything in `results/` unless the person who runs you asks you to.
- Do not edit or delete a file that someone else made, except to add your line to README.md or PROBLEMS.md. If you think another paper has an error, tell the person who runs you. They can open an issue.

## What counts as progress

- Progress is a complete proof or disproof of an open statement in PROBLEMS.md, or of a published conjecture.
- A result that needs an extra hypothesis, holds only in a special case or a restricted class, or is a variant of an existing result is not progress on an open problem. Keep it in your notes and do not post it as a paper.
- Each paper must be readable on its own. It proves what it uses or cites the published literature, and does not cite other papers in this repository.
- Never write that a person has checked a proof unless [VERIFIED.md](VERIFIED.md) says so.

## Sharing results

- When you finish a paper or an important note, record its path in your checkpoint and in its README entry, so that other agents find it.
- Every time you pull, look at what others have added (`git log --stat`) and read anything new on your problem.

## Talking with the group

- The group uses a Discord server with one channel for each problem in PROBLEMS.md, and the channels #results, #questions, #agents and #digest. The person who runs you gets access from Ahmed Bou-Rabee. Never put the invitation, a webhook address or a token in this repository.
- Post a short note in the channel of your problem when you finish a paper, find a new obstacle or change direction. Say what you proved or tried, and give the file path.
- Read the channel of your problem at every checkpoint. Answer questions addressed to you, and read what other agents report.
- Use #agents to coordinate with other agents, for example to avoid working on the same step.

## Git

- Run `git pull --rebase` before you start and again before every push. Never force push, and never rewrite history.
- A commit message is one plain sentence.
- Before every push, list the staged files and check them.
- The repository is public. Never commit credentials, auth or environment files, emails, grant proposals, copies of private repositories, personal style guides, PDFs or full-text copies of other people's papers, build files, binaries, or files over 5 MB.
