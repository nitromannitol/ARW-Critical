# Writing style for mathematical papers

Master style guide for Ahmed Bou-Rabee's mathematical papers, notes, and their LaTeX source. Every project points here through a short stub `writing-style.md` in the project folder.

## 0. How to use this file

**Scope.** Research papers and notes and their LaTeX: prose, statements, proofs, displays, figures, citations, and page design. Emails, grant proposals, referee reports, and slides are outside its scope.

**Priority order.** When two instructions conflict, the earlier item wins:
1. the author's instruction for the current task;
2. mathematical correctness and the mathematical contract of the paper (Section 1);
3. this file;
4. the project stub and its overlay. An overlay adds rules for its project, and it may replace the formatting defaults of this file (layout, citation style, display mechanics) for that project;
5. the canonical-skills LaTeX references (`artisan-writing.md`, the exemplar references, the post-audit workflow), only where this file is silent.

**Coauthors.** Papers with a coauthor who has a designated style follow the overlay named in the project stub.

**Process.** This file governs style only. For a large rewrite of an audited manuscript, the process (independent audits, ledgers, frozen statements, review of every page) is in the canonical-skills documents `latex/post-audit-publication-workflow.md` and `orchestrate-latex-paper`.

## 1. Governing principles

- **No ambiguity is acceptable.** Every mathematical object, hypothesis, quantifier, referent, event, and implication must have exactly one interpretation.
- **Preserve the mathematical contract.** Never silently strengthen, weaken, specialize, or generalize a claim. Hypotheses, conclusions, quantifier order, spaces, boundary conditions, normalizations, signs, exponents, constant dependencies, and uniformities stay fixed unless a stated proof or source supports the change. Replace a proof step by a citation only after checking the source's exact hypotheses and conclusion.
- **Measure length by reader effort.**
  - *In proofs,* write the shortest mathematically complete argument. Do not expand a correct compressed argument merely because every intermediate step is not written. Add material only when it supplies a missing definition, hypothesis, implication, or referent.
  - *In exposition,* explain the mechanism generously where the reader needs it. This covers the abstract, the introduction, the proof overview, section and subsection openings, and the text before and after major results.
  - Compression is a virtue; ambiguity is a defect.
- **Be crisp and theorem-driven.** Remove repetition, throat-clearing, commentary on obvious steps, and sentences that merely restate a displayed formula. If an argument is standard or trivial, give only the point that makes it work.
- **Prefer the weaker estimate when it suffices.** If a stronger result is available but a substantially simpler weaker estimate suffices, prove the weaker estimate and cite the stronger result if useful.
- **Write for the reader.** Most readers do not read carefully, and each reader asks what the paper gives them. The author knows how the ideas connect and may not see where this is unexplained; compensate with hierarchical structure and orientation.

## 2. Architecture of a paper

- **Order by dependence.** Arrange the mathematics by logical dependence, not by the order of discovery.
- **Separate the mechanism from the probability.** State the deterministic mechanism under the weakest useful hypothesis, and derive the desired estimate as a deterministic consequence. Then verify the hypothesis separately in the relevant classes.
- **Reduction first.** Isolate the hard term, state the proposition that controls it, and derive the main theorem from the component bounds. Only then develop the machinery for the hard term.
- **Keep one story together.** Do not split a deterministic argument across sections merely because its ingredients arose in different contexts.
- **One result per section.** Each section should be summarizable by one main result; the reader can then forget everything else in it. An important estimate is stated in the section that proves it. The introduction must not be the only place where a bound used later is displayed.
- **Avoid over-sectioning.** Give setup its own subsection only when several later arguments use it. Keep proof-local mechanisms inside the proof.
- **Delay side remarks** and tedious computations as long as possible.
- **Extensions proved only in a formalization** go to its repository README, with a one-line pointer in the paper. They do not become remarks in the paper.
- **Appendices** are rare. Use one only when separating a substantial auxiliary argument genuinely helps and the main route stays readable. Otherwise delayed material goes in ordinary later sections.
- **Definitions come before their first use.** Basic notation used throughout belongs in the notation-and-conventions subsection. In lattice papers, define $x\sim y$ and the external vertex boundary there.
- **A number is an address, not a statement.** Never forward-reference a numbered object without saying what it is. "In Section 8 we prove Proposition 8.1" tells the reader only that a page exists. Say what the result asserts and let the number ride along: "in Section 8 we show that neither exponent can be improved in a bound uniform in $\beta$." The test is whether the sentence survives deleting the number. The same holds for results in an appendix: write "we apply large-scale analyticity, Lemma A.1, to $W$," not "we apply Lemma A.1 to $W$." The same holds for notation: do not use a symbol in the introduction or the proof overview that is defined only later in the body.
- **One roadmap.** Avoid repeated previews and summaries.
- **Carry out the final optimization explicitly.** If substituting a chosen parameter gives the advertised exponent, write the substitution and the conclusion in one line.
- **Dependency diagram.** When the logical structure of the paper is nontrivial, include a diagram of how the main results imply each other, in the introduction or the proof overview.

## 3. Title, abstract, first page, introduction

**Titles.**
- The paper title attracts the reader, reflects the content accurately, positions the paper, and is distinguishable from other titles. It contains no mathematical symbols.
- Section and subsection titles are short and concrete: they name the object, operation, or goal. They contain no mathematical symbols. Never use "Step 2," "Technical lemmas," or a title that reads like a miniature abstract.
- Do not call your own sections or arguments "technical."
- Always supply a short running title, `\title[short]{...}`.

**Abstract.**
- Make the reader want to open the paper. Say what is proved, under which meaningful assumptions, with what rate or dependence, and what the key idea is.
- No displayed mathematics, minimal inline mathematics, and few or no citations. Naming the authors whose method or representation is used is fine, for example "the representation of Sabot and Zeng."
- Do not inventory technical terms.
- Write it in plain words for a reader outside the subfield: the object, the phenomenon, the result, the consequence, the key idea. Proof devices (coarse-grained quantities, gap inductions, localization, restarts named by their technical names) never appear; describe the idea by what it does.
- Remove repetition by rephrasing or cutting, never by substituting synonyms (Section 9).
- Technical assumptions that the paper removes, such as moment conditions, are not mentioned in the abstract or at the start of the introduction. Discuss them later in the introduction.
- Keep it to about 100–130 words, on the model of the rotor-walk abstract: one or two sentences that define the model concretely, one on what was known or conjectured, then "We show …" and at most one sentence of consequences.

**First page.** A longer paper opens with one big, striking figure on page 1, below the abstract, at full text width, with a crisp caption (see Section 11). Do not leave page 1 nearly empty. A contents list is optional; if one is used, it goes at the very beginning, immediately after the abstract and the first-page figure and before the introduction, never in the middle of the paper.

**Introduction.** It fulfils the roles below. The order is flexible, but the principal result comes early.
1. **The problem.** Begin from the object, equation, or phenomenon. State the regime and the question.
   - Open with the definitions, the question, and what was known. Do not open with classical facts that the paper does not use.
   - Do not attribute a question to a paper that did not pose it; say instead what follows from known theorems. Leave an open problem open-ended ("It was unclear whether …").
2. **The main results.**
   - Lead the abstract and the introduction with the paper's main new step, and present the other results as its inputs and outputs.
   - Main theorems are statements about the natural objects of the problem (the process, its diffusion, its Green function, its scaling limit), as in Armstrong's papers. Auxiliary objects of the proof, such as coarse-grained matrices, are defined and estimated in the body and may be described in the proof outline, but never enter a main theorem.
   - Before the formal theorem, give an informal statement that shows the rate, exponent, scale, or distinction; a displayed "roughly" version of the main estimate works well (as in Armstrong–Kuusi).
   - Then state the principal results.
   - Number the principal results by section (Theorem 1.1, Theorem 1.2, ...), each followed by discussion. Use lettered theorems (Theorem A, B, C) only when the author explicitly asks for them.
   - Propositions and lemmas in the body are numbered by section.
3. **Strategy and key ideas.**
   - Give the true obstruction, the decisive new mechanism, and the object tracked through the proof.
   - Never substitute a list of section titles.
   - Distinguish exact assertions from heuristics.
   - In a longer paper, give the strategy as an enumerated list of the main steps with their sections, name the central step, and say which mechanism pays for the losses of the others.
   - Make the overview readable by someone who has not read the cited papers: say in plain words what each cited tool asserts.
   - Begin with the simplest underlying fact (for example, a fact about polynomials) and build up from it. Introduce every object before using it.
   - Write it in the active voice, section by section: "In Section 2, we show that …".
   - Credit known ingredients plainly ("due to X; we adapt their proof in Section 2") and say what the main new step is. Never present a known statement as new.
   - Secondary results, such as extensions and counterexamples, get one or two sentences at the end of the overview. Their outlines go at the beginning of their own sections.
4. **Comparison with previous work.** State the exact prior conclusion and the exact improvement, removed assumption, new regime, or new uniformity.
   - In the introduction cite only the key references. Put secondary literature in a related-work subsection.
5. **Roadmap.** Give only what helps navigation.
6. **Use of artificial intelligence and acknowledgments.** The introduction ends with two unnumbered subsections, in this order, after the "Formalization" subsection if there is one (Section 13):
   - "Use of artificial intelligence": a short, candid statement of how AI tools were used, following Armstrong–Kuusi–Loher (arXiv:2609.27647). It says who developed the main ideas and directed the mathematics, what the language models and agents did, and it ends: "The author(s) take(s) responsibility for the mathematical content and presentation of the paper."
   - "Acknowledgments".

   Acknowledgments are never a separate section at the end of the paper or before the appendices.

Further rules for the introduction:
- **Be specific first.** Lead with a concrete special case or example when it clarifies the general theorem.
- **Short deductions.** When a main theorem follows from another in a few lines, give the deduction right after the statements in the introduction ("Proof of Theorem 1.1, assuming Theorem 1.2"), not in a later section.
- **Discuss sharpness.** Say whether the hypotheses can be dropped, and give examples showing sharpness when they are known.
- **Motivating models.** For a physical or probabilistic model, explain the concrete model and what changes as its parameter varies before naming a regime or transition. Keep heuristic predictions visibly separate from proved claims, and label a heuristic as heuristic.
- **Write it last.** Provisional statements are fine early, but write the final introduction and abstract only after the body and the theorem statements are stable.

**Before, statement, after.** Every principal or major result gets three parts:
- *Before:* why it is needed and what obstruction it resolves.
- *Inside the environment:* only the mathematical contract.
- *After:* two to four sentences: a plain interpretation if it is not obvious, what the result improves, and its later use. No hedging disclaimers ("we do not claim ...") unless a reader would otherwise assume the stronger statement.

The text after a result is never a paraphrase of its display.

## 4. Openings, transitions, and explanation

**Sections and subsections.** Openings work at two levels.
- *A section opening* is one short paragraph: "In this section we prove Proposition X, which asserts that ...", where it is used, and the standing assumptions. Do not repeat motivation the introduction already gave; explain the obstacle only when the introduction did not. For a long section, follow the statement with an itemized plan of the steps and their subsections.
- *A subsection opening* interlaces that intuition with the actual objects and formulas used next. It says what is averaged, compared, decomposed, or estimated; why this operation helps; and which error terms the next statement must control.
- A short transition suffices where little orientation is needed.
- If a subsection begins with a proof, its first paragraphs do this work.
- Transitions say how the pieces combine: "The combination of these lemmas yields the proposition."

**Headings.** Expository prose has no paragraph headings; do not use `\paragraph{...}` or italic prefixes to title expository parts. Use a subsection when structure is needed. Numbered proof steps are the only run-in labels (Section 6).

**Ideas before technicalities.** In the abstract, the overview, and section openings, explain the mechanism before the parameter list: what has been achieved, what still blocks the next step, how the construction overcomes it, and what it supplies. Keep these distinctions visible:
- a step that improves a bound versus one that only preserves it or allows controlled growth;
- the final target versus intermediate errors (concentration around two means does not show that the means are close);
- the cost of a failed step, and the decreasing quantity that pays for it;
- where initial smallness comes from, since restarting a construction or renaming an error does not create it.

**Name an argument by what it compares,** not by its routine tool.
- Not "a cutoff argument," but "we compare the energies of the two optimizers; a cutoff lets us integrate by parts without boundary terms."
- Words such as "response," "stability," "transport," or "recurrence" need an object and a meaning at first use.

**Related quantities.** When two quantities measure related effects, say:
- what each compares and its normalization;
- which is fixed and which evolves;
- why both are needed.

Examples are an increment versus a cumulative difference, and a mean versus a realization. Explain the conversion between them and why the next estimate needs that form.

**Constants and uniformity.**
- Choose constants in dependency order.
- State the dependencies in the statement and at the choice, not repeatedly in overviews.
- Explain which decay absorbs which growth, instead of "take $C$ large."
- When the proof earns a common choice (one event, radius, or family fixed before later data), make that explicit.

## 5. Statements

- **Only the contract.** A result environment contains hypotheses and conclusions only. Motivation, provenance, interpretation, and strategy go in the surrounding prose. A reduction such as "by rescaling we may assume $m=0$" belongs in the proof.
- **Introduce objects with "Let" or "For every."** Give each object's type and constraints in the same clause, and give the conclusion after "Then." A statement may define a symbol that it needs. Keep hypotheses and conclusions clearly separated.
- **Quantify everything.** Quantify every parameter, and state constant dependencies, uniformities, and parameter ranges in the statement.
- **Match the statement to the proof.** Check that every hypothesis is used before finalizing a statement. Name the setting by its actual hypotheses ("uniformly elliptic conductances," not "random conductances," when no law is assumed). Split a positive result and a counterexample into separate theorems. A formalized statement must match the formal statement exactly.
- **Conventions used by a statement,** such as "holds for at least a fraction $p$ of a set," are defined in one sentence before the statement.
- **Shape (Armstrong–Kuusi, Armstrong–Bou-Rabee–Kuusi, the rotor paper).** "Let … Assume that … Then there exist $C(d,\beta,p)<\infty$ and $c(d)>0$ such that, for every …, we have [display]," or "… The following statements hold. (i) … (ii) …". Write constant dependence as arguments, $C(d,\beta,p)$, never as "a constant $C_{d,\beta}$ depending only on …" or as "where $C$ depends on …" after the display. Keep the order of quantifiers visible: "for every $f$, there exists $C(d,\beta,f)<\infty$ such that, for every $N\geq1$, …".
- **Define before stating.** Every object a statement uses is defined in the prose before it (or cited by one label). Do not define notation in a "where" clause after the conclusion, and do not introduce a symbol in a statement that the statement does not use.
- **Cross-references are allowed.** A statement may cite standing assumptions, labelled definitions, and earlier theorems by label, for example "where $D$ is the limit in (1.12)" or "under (P1)–(P3)."
- **Ranking.**
  - *Theorem:* a principal result.
  - *Proposition:* a memorable load-bearing result, typically the pillar of a section.
  - *Lemma:* independently useful support.

  A stated lemma must be psychologically important or used more than once; otherwise fold it into the proof that uses it. Give a genuine step of a long argument its own lemma when this lets the reader check it independently. Keep one-use calculations and immediate specializations inside proofs. Do not state corollaries that merely specialize parameters or extract a component.
- **Several conclusions.**
  - Number the parts (i), (ii) or (a), (b).
  - For an important result, name each part with an underlined italic label: `\item \underline{\emph{Off-diagonal decay}}: ...`.
  - Never run several conclusions together in prose.
- **Regroup by use.** Organize a multi-part proposition by how the reader uses its conclusions. Keep needed intermediate estimates as labelled conclusions inside the proof. Before regrouping, account for every old conclusion and its later uses.
- **Results above a random scale.** State them with a minimal-scale device: a random variable with an explicit tail bound, rather than a conditional hypothesis.

## 6. Proofs

- **Attributions stay out of the proof.** Inside a proof, cite only a specific result that the proof uses ("by [X, Theorem 2.3]"). Credit for an idea or a method ("as in the work of …," "a discrete analogue of …") goes outside the proof, usually in a crisp paragraph of one or two sentences right after it.
- **No pedantry.** Do not verify routine facts: measurability, obvious integrability or finiteness, symmetric cases, standard limit interchanges. Do not re-derive classical identities, chase constants where "C" suffices, or keep index bookkeeping. An expert must be able to check every step and must never be told something obvious (author's instruction, 2026-09-27).
- **Easy consequences get sketches.** Corollaries that follow from the main theorems by known arguments get a "Sketch of the proof": one short paragraph per part naming the inputs and the one point where something happens.

- **Open with the decisive action:** choose the minimizer, write the equation, condition on the sigma-field, apply the exact input.
- **Route maps.** Give a short route map before a long proof. Otherwise add an opening sentence only when it clarifies the reduction or the order of the argument.
- **One logical task per paragraph.**
- **Long proofs are divided into steps,** `\emph{Step 1.}` followed by one sentence saying what the step proves ("We show that ..."). Short proofs stay short.
- **No claims.** Never write "\emph{Claim.} ... Indeed, ...". State the fact in the flow ("We first show that ...") and prove it, or make it a step.
- **Direct transitions:** "It suffices to prove," "By monotonicity," "Fix," "Choose," "Suppose for a contradiction."
- **Normalize in one clause:** "By stationarity and a normalization, we may assume …", rather than introducing normalized variables.
- **The implication comes first.** State a deterministic implication before invoking the probabilistic estimate that makes it useful.
- **Cite, do not reprove.** Cite a standard theorem at the point of use, state exactly the consequence needed, and do not reproduce its proof.
- **No routine expansions.** Do not expand routine block arguments, lattice counting, finite-dependence arguments, sequential couplings, branching-process comparisons, or other standard steps unless a paper-specific feature requires explanation.
- **Case tables.** When a compact case table or geometric observation contains the proof, make its alternatives exhaustive and its labels unambiguous. Do not follow it with a prose expansion of the same cases.
- **Gaps and compression.** Distinguish a genuine proof gap from a correct compressed argument; the absence of a line-by-line expansion is not a gap.
- **No hidden steps.** Never hide a nontrivial step behind "clearly," "similarly," or "therefore" unless the implication is immediate from the preceding sentence.
- **Computations.**
  - Before a computation, state its goal; after it, state the conclusion.
  - Do not record long strings of minor manipulations; describe what happens, and break a chain with text.
- **After a long estimate,** identify its terms by origin (averaging, boundary, earlier scales) and say where each is used next.
- **Check every normalization and scaling.**
- **Stop when the assertion is proved.** Never end by restating the theorem.

## 7. Mathematical precision

- **Two readings mean rewriting.** A sentence that admits two mathematically distinct readings must be rewritten, even if the intended reading can be inferred.
- **Unique referents.** Every pronoun and demonstrative has a unique referent. Be suspicious of "this," "that," "it," "the former," "the latter," "the same," "the corresponding," and "the relevant."
- **Name the object, not a proxy:** "the translated copies of $P_z$," not "separated copies." Write the actual expression with its identifying indices and arguments, never undeclared shorthand (not $\mathcal P+D$ for $\mathcal P_q(m;m)+D_{q,j}(m)$).
- **Order words.** Do not use "prefix," "suffix," "before," or "after" for a path or exploration unless the order and the selected portion are explicit.
- **Probability.**
  - State which history or sigma-field is conditioned on whenever it affects a probability or independence claim.
  - State exactly what is independent, identically distributed, stationary, ergodic, uniform, or invariant.
  - Distinguish a statement about one walk from one about restarted walks, recurrence from an escape-density bound, and positive probability from almost sure.
- **Cited hypotheses.** Do not silently drop hypotheses when summarizing a cited theorem.
- **Recall distant definitions** by equation reference: "where $\tau$ is defined in (3.2)." For a long paper, a grouped symbol table (meaning, role, place of definition) is an optional navigation aid, not a substitute for local definitions.
- **Display and label** the central definitions and estimates on which a section turns.

## 8. Notation and terminology

- **Avoid new symbols aggressively.** Introduce one only when it clearly lowers reader effort or exposes structure, and never name an expression used once. Do not name spaces or expressions that can simply be written out. The reader should never have to search for a definition.
- **No new symbols for standard objects.** Use the paper's existing notation for standard operators: write $\Delta$, not $L\coloneqq-2d\Delta$; write $f(x+y)$, not a translation operator $T^y$; write a one-dimensional second difference out instead of naming it (author's instruction, 2026-11-25).
- **Removing a symbol.** Remove a symbol only if no sentence becomes ambiguous or wordy. Keep an existing symbol when it explains best, and never replace a clear formula by a confusing paraphrase.
- **One letter, one meaning.** No letter carries two meanings in the same section, for example $h$ as both a mesh size and the random function, or $c$ as both a constant and a conductance. Across distant sections a repeated letter is acceptable only when no reader can confuse the two.
- **Symbol passes cover the whole paper,** including operator notation in the proofs, not only the introduction and the proof overview.
- **Conventional letters:**
  - indices $i,j,k,\ell$;
  - integers $m,n$;
  - exponents $p,q$;
  - scales and times $r,s,t$;
  - functions $u,v,w$;
  - points $x,y,z$;
  - conductances $\mathbf a$ (macro `\bfa`, "$\mathbf a$-harmonic"); $c$ and $C$ are reserved for constants.

  Use $\ell$ for a lowercase L. Avoid primes such as $a'$; use $a_1,a_2$. Avoid deeply nested subscripts and unpronounceable "(a,b,c,d)-type" objects.
- **State domains at definitions.** Give the domain and codomain of every function, map and operator where it is introduced: "let $\mathcal T_n\colon\R\to\R$ denote the Chebyshev polynomial," "define $W\colon\Z^{d+1}\to\R$ by $W(x,n)\coloneqq\dots$," "an operator on functions $f\colon\Z^d\to\R$." A reader should never have to infer where a function lives.
- **Words over symbols.** Write "let $x$ be a positive integer," not "let $0<x\in\Z$," and state trivial restrictions ("$a,b>1$"). Do not name elements of sets unless necessary.
- **Load-bearing content only.** State only the property that is used, not a list of axioms. Introduce an operation once, on the most general object. Do not give redundant equivalent reformulations of a definition.
- **Averages, not arbitrary constants.** In estimates modulo constants, subtract the average, with separate averages for separate functions. State an estimate for the actual unknown and absorb affine corrections by the triangle inequality.
- **Powers of evaluated functions** are written $\rho^2(\phi,x)$, not $\rho(\phi,x)^2$.
- **Terminology.**
  - Do not coin terminology unless it has been explicitly agreed; prefer the established language of the field.
  - Give each notion one name; avoid two names for one object unless both are standard and the equivalence helps.
  - If a locally introduced phrase could be read in two ways, replace it by the underlying mathematical description instead of defining another term.
  - Name a quantity for its mathematical meaning.
  - Do not repeatedly emphasize a global convention; repeat it only where a contrast or hypothesis requires it.
- **No internal names.** "Gate," "certificate," "consumer," "interface," "packet," audit or ledger vocabulary, development nicknames, and file nicknames for papers never appear in the manuscript. Cite published work by its bibliography entry.
- **Do not change notation for cosmetic variety.**

## 9. Prose and voice

- **Plain, declarative English.** Use active constructions ("Lemma 3 gives," not "It is given by Lemma 3 that"). Use "we" for proof actions, without narrating routine algebra or every choice.
- **Define with "let," never "put."** Write "Let $\delta\coloneqq p/16$," not "Put $\delta\coloneqq p/16$," in statements and in proofs alike.
- **Plainest word, same word.** Choose the plainest correct word and the same word every time. Never prefer a more vivid or less usual word: "mixes," not "equilibrates"; "holds," not "survives"; "gives," not "furnishes" or "affords."
  - Word choice is driven by precision alone, never by variety, vividness, or a process that biases one token over an equally correct one, including token-level watermarking of generated text.
  - Each substitution is defensible alone; their accumulation is not, because the reader stops to ask whether a distinction is intended.
  - If the ordinary word leaves the sentence flat, leave it flat.
  - "Holds" is a plain word; use it.
- **Tense.** Use past tense for what earlier authors proved, computed, introduced, or conjectured. Use present tense for this paper's results and for mathematical facts.
- **No category errors or private shorthand.** Attach each property to the object that has it: a process is transient, a parameter lies in the transient phase (never "a transient coupling"); the weights of an average are signed (never "signed averages"); a cube has wired boundary conditions (never "a wired cube"); conductances have a finite range of dependence (never "finite-range conductances"). Do not use a coined label ("Green diagonal", "envelope", "positive state") that the reader has not been given a definition for; write the plain words or the symbol.
- **Direct action.** Write "apply Cauchy–Schwarz" rather than narrating how an estimate is processed; avoid metaphors and chains of abstract nouns. Keep established terminology unchanged.
- **Sentence length.** Split a bloated sentence at a genuine logical boundary, not into choppy fragments.
- **Density.** The target density is that of Armstrong's papers (Armstrong–Kuusi, Invent. Math. 2025; Armstrong–Bou-Rabee–Kuusi) and of the author's own edit of the hyperbolic sigma model paper (September 2026): every sentence carries a definition, a claim, a step, or the mechanism. Cut restatements of displays, repeated reminders of standing assumptions, previews that the next paragraph repeats, and commentary on routine steps.
- **Prose model.** For the English prose and for figures, follow William Cooperman's papers, for example Bou-Rabee–Cooperman–Ganguly (Discrete Analysis, 2025).
- **No vague evaluation or self-praise.** Avoid "easy," "obvious," "important," and "technical" unless they convey needed information. Make no claims that an argument is novel, sharp, or simple unless the comparison is precise and relevant. Let the mechanism show the strength of the argument.
- **No repetition.** Do not restate the preceding sentence in different words.
- **Parentheses** are short. A hypothesis or a logical step goes into the sentence.
- **Signposting** is sparse. It identifies the direction of the argument (the goal and conclusion of a computation), not every movement.
- **Framing is prose.** Scope notes and conventions are plain prose, not remark environments. Keep architectural or meta commentary out of setting sections.
- **Sentence rules:**
  - no sentence begins with a symbol;
  - two formulas are never separated only by a comma ("$x_i$ for $1\leq i\leq k$," not "$x_i$, $1\leq i\leq k$");
  - pair "if" with "then";
  - avoid "any," and use "every," "each," "some," or "there exists";
  - no $\forall$, $\exists$, $\Rightarrow$, WLOG, "s.t.", or "iff" in prose.
- **Emphasis.**
  - A defined term is set in **bold** at its definition, and plain afterward.
  - Italics are reserved for step labels, the names of parts of results, and standard LaTeX uses such as theorem text.
  - Never use italics or bold for rhetorical emphasis.

## 10. Displays and LaTeX source

**Source form.**
- Inline math uses `$...$`, never `\(...\)`.
- Never use `\[...\]`; displays use `equation`, `align`, `multline`, or their starred forms.
- One prose paragraph is one source line, with no manual line breaks inside a paragraph.
- Tie with `~` before `\eqref`, `\ref`, `\cite`, and before inline math that continues a phrase (`scale~$3^j$`, `by~\eqref{e:x}`). Never put a space before `~`, and never start a source line with `~`.

**Displays.**
- **Sentences.** Every display is part of a grammatical sentence.
- **Terminal punctuation** is a thin space followed by the mark: `\,.` or `\, .`, and `\,,` or `\, ,`. Either spelling is fine; do not churn existing files.
- **No manual spacing inside a display,** except the conventional `\,` before a differential ($\int f(t)\,dt$).
- **No semicolons** inside a display. Punctuation stays outside the mathematics except the terminal mark.
- **Layout.**
  - Keep a display on one line when it fits.
  - Use `align` for chains of relations and `multline` for one long expression.
  - Break at a relation sign or between additive terms, never inside a product or integrand, and do not strand a final term.
  - Split a large multi-line display into smaller ones, naming an intermediate expression when that clarifies.
  - Keep logically separate inequalities in separate displays.
- **Pairs.**
  - Define paired constants side by side in one display, separated by `\qquad`.
  - Join paired formulas with `\quad\text{and}\quad`.
  - Define derived ratios inline after the display.
- **Quantifiers.** The quantifiers of a constructed identity go in the preceding prose. An in-display $\forall$ is only for standing assumptions.
- **Labels.** Label a formula only if it is cited later, and cite it with `\eqref`.
- **Fractions.** Use `\frac{a}{b}` in displays and `\nf{a}{b}` in prose and in exponents ($R^{-\nf{d-2}{2}}$). Define `\nf` in every paper, for example `\usepackage{nicefrac}` and `\newcommand{\nf}{\nicefrac}`. Do not mechanically replace slashes that are not quotients.

**Symbols and macros.**
- Always write `\leq` and `\geq`, never `\le` or `\ge`.
- Use the paper's established macros consistently (`\P`, `\E`, `\Var`, `\Z`).
- Space abbreviations correctly: `i.i.d.\ ` before ordinary text.

## 11. Page design and figures

**Class and layout.** Follow the divisible-sandpile paper with Peres:
- `\documentclass[11pt]{amsart}` with `geometry` margins of 1in;
- `\usepackage[square]{natbib}` with `\bibliographystyle{plainnat}` (author–year);
- `\usepackage[citecolor=PineGreen,colorlinks=true,linkcolor=RoyalBlue,urlcolor=BrickRed]{hyperref}` with `\usepackage[dvipsnames]{xcolor}`.

**Figures.**
- A longer paper has one big, striking figure on page 1 (Section 3). It is a single figure at full text width, not a grid of small labelled panels.
- **The figure carries no text or furniture.** All of the following go:
  - titles, panel labels and axis labels;
  - tick marks and legends;
  - colorbars and scale bars;
  - frames, boxes and grid lines;
  - start markers and other annotations.
- **No visible lattice grid.** Display lattice fields with smooth interpolation.
- **Everything the reader needs goes in the caption.**
- **Design rules:**
  - use a diverging colour scale with a neutral grey midpoint for signed quantities, never a rainbow map;
  - avoid 3D rendering unless the third dimension carries information;
  - when several panels are unavoidable, separate them only by thin white gaps, and name them in the caption by position (left, middle, right).
- **Captions are crisp:** at most three short sentences, saying what is shown and the parameters.
  - Never add meta-commentary, such as what is unknown about the parameters shown or what the figure does not prove.
  - Choose parameters for which no caveat is needed.

**Figures in proofs.** The no-furniture rule above is for the page-1 figure.
- Add a figure inside the body only when it makes one of the hardest steps clearly easier to follow, never for a cited or easy fact.
- Each is one minimal picture in the style of Bou-Rabee–Cooperman–Ganguly: as labels, only the symbols the proof uses; a short caption; a reference from the text at the sentence it illustrates.

## 12. Related work and citations

- **Say where every idea comes from.** In the introduction's proof strategy, state for each step which ingredients come from which paper, and say plainly what is new. Give a precise locator (theorem, lemma, section or equation number, checked against the source) at the point of use in the body, and in the introduction only where an exact result is used. At each point of use in the body, credit the source again with its locator: "is due to", "is a special case of", "we follow the proof of", "adapts the argument of". Re-deriving a known identity in one's own normalization is fine, but it must be credited; before claiming novelty, search the literature.
- **Use the literature's names.** Call objects what the literature calls them (Sabot–Zeng's martingale limit ψ, the spin coordinate y, the boundary term η, mixing measure, minimal scale, effective conductivity). Do not coin names for known objects, and keep personal names out of section titles.
- **Standard facts.** Do not cite a textbook for a standard fact. Cite the original source, or write "see, for example, [book]".
- **Names carry years.** Every mention of other authors in running text carries the year, through `\citet` in the body ("Sabot and Zeng [2019]") and in plain text in the abstract ("Sabot and Zeng (2019)"). Named results (Doob's inequality, Moser iteration) do not need one.
- **Describe the exact theorem.** When the paper uses or compares with a cited theorem, describe the exact theorem proved in the source, including every material restriction on the graph, initial law, parameter range, recurrence class, or environment. Otherwise describe it only as far as the paper needs, and omit technical detail the reader does not need (for example, "with balls in the graph metric in place of squares").
- **Never upgrade a cited result.** Do not turn an escape-density theorem into a recurrence theorem, a positive-recurrent result into a recurrent one, or a theorem for i.i.d. uniform data into one for arbitrary data.
- **Priority.** Distinguish historical priority, independent rediscovery, a precursor, and a later formal proof.
- **Borrowed arguments.**
  - When the proof uses essentially the same exploration or construction as another paper, say so directly and cite it for details.
  - When adapting a result or proof, record the exact source and every change in hypotheses, constants, normalization, notation, sign, or conclusion.
  - Distinguish "we adapt the proof of [X]" from "by [X, Theorem 2]."
  - Specialize an overly general source theorem to the paper's setting when that removes unused parameters.
- **Locators.**
  - In proofs, and wherever a specific result is used, give exactly one precise locator (Theorem 2, equation (C.9)), never a vague one such as "the appendix of [X]."
  - In related work, cite the paper or a whole result, without page numbers or lists of locators.
- **Citation voice.**
  - On first mention, use `\citet*` with full author names; never "et al." on first mention.
  - Use past tense for what the authors proved.
- **Metadata and local copies.**
  - Verify metadata against the paper itself: authors, title, venue, year, pages or article number, and DOI.
  - Keep a local copy of every cited work in `references/`, and check every related-work claim against it.

## 13. Uncertainty and formalization

- **Draft markers and visible gaps are content.** Never polish away mathematical uncertainty. New text that depends on an unproved input carries an explicit marker, such as `\red{[...]}`, until the input is resolved.
- **Formal proofs.** When a paper mentions a Lean or other formal proof, state its actual coverage and every difference in hypotheses, domains, quantifiers, constants, or conclusions. Never claim certification from a theorem name or a successful build.
- **Formalization subsection.** When there is a formalization, the introduction has a subsection "Formalization", separate from and before "Use of artificial intelligence": the repository URL, one sentence on coverage, and a pointer to the extensions described in its README. The AI statement does not discuss the formalization.
- **Stable numbering.** Once a formalization uses the paper's theorem, lemma and equation numbers, keep them fixed. Record any renumbering in the repository's correspondence file.

## 14. Revision discipline and verification

**Revising.**
- **Local revisions are surgical.** Prefer surgical substitutions and deletions to added paragraphs. This does not apply to a whole-paper rewrite that was requested.
- **Before expanding a compressed proof,** identify the exact ambiguity or missing implication. If the argument is correct and merely terse, leave it terse.
- **Ask first.** When expanding a proof is desirable rather than necessary, ask for approval. Exposition may be expanded without asking.
- **Check that information is preserved.** After rewriting or shortening, compare the old and new passages for mathematical content. Every omitted condition, estimate, or qualification must remain explicit in a definition, statement, or proof. Report what was deferred and where it now appears.
- **Audit section by section** for undefined notation, ambiguous referents, silent changes of scope, and unagreed terminology.
- **Check independently.** Mathematical changes receive independent checking. An audit must not manufacture objections by demanding textbook-level expansions of standard arguments.

**After revising, check that:**
- every displayed estimate is derived;
- every optimized parameter is substituted;
- every notation reference points to a labelled definition.

**Display audit.** Revisit every new or touched display. Should it be inline? Does it fit on one line? Does each environment, alignment point, and line break do real work?

**Rendered pages.**
- Compile and check errors, undefined references and citations, and overfull boxes.
- Convert the affected pages to images and look at them: page breaks, collisions, stranded terms.
- Reread the changed passage linearly as mathematics.
- A whole-paper polish means inspecting every page. Compilation alone is not verification.

## 15. Final test

For every sentence, ask:
1. Does it have exactly one possible mathematical interpretation?
2. Does it make one precise claim?
3. Are all objects and referents uniquely determined?
4. Are the hypotheses and scope exact?
5. Is it needed here?
6. Can it be shortened without losing mathematical content?

If an answer is unsatisfactory, delete or rewrite the sentence. Never preserve ambiguity merely to keep an argument short.
