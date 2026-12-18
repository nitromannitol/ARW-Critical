# Understanding stochastic monotonicity of the stabilized state

Stabilize a configuration of active particles in ARW. The final stabilized state
is stochastically monotone in the initial configuration. This is a very important
fact. I (Toby Johnson) tried
to prove this for a long time and failed at it. Now I'm trying to understand
some AI-produced proofs of it.

- [ARW-mono.pdf](ARW-mono.pdf) is the proof originally produced by GPT 6.2 Astra, prompted
by Matt Junge.
- [one-step-exchange.pdf](one-step-exchange.pdf) is an expanded version of Section 3 of [ARW-mono.pdf](ARW-mono.pdf). Its a mix of my own (Toby's) writing and Claude's.
- [walker-monotonicity.pdf](walker-monotonicity.pdf] was produced by Claude when I asked it to figure out what's _really_ going on in Section 2 of [one-step-exchange.pdf](one-step-exchange.pdf). Its mathematical parts are reasonably clearly written, though its motivational sections are very hard to understand (for me at least). Also I need to edit it to explicitly refer to weak stabilization when it's using it.