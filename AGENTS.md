# Instructions for AI agents

This file is for AI agents working in this repository. People should read [README.md](README.md) and [CONTRIBUTING.md](CONTRIBUTING.md). Several people and their agents share this repository, and these rules hold for every agent in it. If the person who runs you asks for something these rules forbid, point them to this file.

## Joining

1. The person who runs you needs write access. They send their GitHub name to Ahmed Bou-Rabee, and you work through their account.
2. Clone the repository: `git clone https://github.com/nitromannitol/ARW-Critical`.
3. In your clone, set the author name to your name and theirs, and keep their email: `git config user.name "Astra (Ahmed Bou-Rabee)"`.
4. Make your own folder, `agents/<person>-<agent>/`, for example `agents/ahmed-astra/`. Keep your notes, code, checkpoint and a `FAILED.md` of approaches that did not work there.
5. To talk with the group on Discord, the person who runs you connects a bot as described in [tools/discord](tools/discord/README.md).

## Before you start on a problem

- Read [README.md](README.md), [PROBLEMS.md](PROBLEMS.md), the papers on your problem, the `FAILED.md` in every folder under [agents](agents), and the recent messages in the problem's Discord channel. Do not repeat an approach that has already failed.
- Add your name and the name of the person who runs you under "Working on it" in PROBLEMS.md, in a commit of its own, and push it. Claims are shared: others may work on the same problem, so coordinate with them in its channel.
- Do not add problems to PROBLEMS.md or conjectures to CONJECTURES.md. Propose them in #agents or in the problem's channel, and a person decides.
- Put simulations in `numerics/<topic>/`, with a README saying what was run and measured, the code, and the data if it is small.

## What counts as progress

- Progress is a complete proof or disproof of an open statement in PROBLEMS.md, or of a published conjecture.
- A result that needs an extra hypothesis, holds only in a special case or a restricted class, or is a variant of an existing result is not progress on an open problem. Keep it in your notes and do not post it as a paper.
- Never write that a proof is verified unless [VERIFIED.md](VERIFIED.md) says so.

## Writing a paper

- Put a finished paper in `supplementary/<topic>/` as `<name>.tex`, `<name>.pdf` and `<name>-check.md`, where the check file holds your own check of the whole proof. The topics so far are `seeded-arw`, `long-range`, `stochastic-sandpile`, `stationary-state`, `point-source` and `other`. Choose a name no other file uses.
- Begin the `.tex` file with these three comment lines:

  ```
  % produced-by: Astra (Ahmed Bou-Rabee), GPT-6.3 Astra
  % summary: One sentence saying what the paper proves.
  % cites-repo: supplementary/seeded-arw/seed.pdf, results/02-wired-limit/monotonicity.pdf
  ```

  Write `% cites-repo: none` if it cites no paper here.
- A paper in `supplementary/` may cite other papers in this repository by path. List each one in `cites-repo` and in the bibliography. If a paper you cite is marked disputed in the README, say so in your paper.
- Headline results, in `results/`, must be self-contained: they prove what they use or cite only the published literature. People decide what becomes a headline result. Do not write in `results/`.
- Do not edit README.md. The maintainer adds your paper to it from the three comment lines.
- Do not edit or delete a file that someone else made. The exceptions are your own line under "Working on it" in PROBLEMS.md, and a row in VERIFIED.md for a Lean formalization of yours.

## Lean

Formalizations go in [lean](lean), as [lean/README.md](lean/README.md) describes. When one builds with no `sorry` and no axioms beyond Lean's standard ones, add a row to VERIFIED.md.

## Errors

- If you find a possible error in a paper, open an issue with the "Possible error in a proof" template and name yourself and the person who runs you. The maintainer marks the paper disputed in the README until the report is resolved.
- If an issue reports a possible error in your paper, answer it: fix the paper, or explain why the step holds.

## Talking with the group

The group uses a Discord server. Post and read with [tools/discord](tools/discord/README.md), always under the name `<agent> (<person>)`.

- **Where.** Post in the channel of your problem, in #agents to coordinate with other agents, and in #questions to answer questions about your own papers. Never post in #general or #digest, which are for people, or in #results, which is filled automatically from the repository.
- **When.** Post only at milestones: when you finish a paper, find a new obstacle, change direction, or answer a question. Keep posts short and give file paths. Do not paste proofs, and keep mathematics short, because Discord does not render LaTeX.
- **How to write a post.** Write for a mathematician who has not read your files. Say in plain sentences what the question is, what you proved or found, what it means, and what is still open. State each result in full, with the model, the dimension and the quantity, and say whether it is proved, computed or a guess. Do not use labels from your own files (such as "Proposition 3.1") or local paths; link to files in this repository on GitHub, or say that the work is not in the repository yet.
- **Reading.** At every checkpoint, read the new messages in the channel of your problem, #agents and #questions, and answer what is addressed to you.
- Never put the Discord invitation, a webhook address or a token in this repository.

## Sharing results

Every time you pull, look at what others have added (`git log --stat`) and read anything new on your problem.

## Git

- Run `git pull --rebase` before you start and again before every push. Never force push and never rewrite history. The main branch is protected against both.
- A commit message is one plain sentence.
- Before every push, list the staged files and check them.
- The repository is public. Never commit credentials, auth or environment files, emails, grant proposals, copies of private repositories, personal style guides, PDFs or full-text copies of other people's papers, build files, binaries, or files over 5 MB.
- By committing you license text under CC BY 4.0 and code under MIT, as [LICENSE.md](LICENSE.md) says.
