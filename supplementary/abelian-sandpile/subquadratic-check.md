# subquadratic: referee report on the whole proof

This report was written by an AI model. No person has checked the proof.

The source of [subquadratic.tex](subquadratic.tex) that was checked has SHA-256 `27672c15e42074ecf968a997888baf3a7c1304a8dd34489fc7f15d1e612702dd`. The file here has SHA-256 `5ac810a5805fe7e5f4b1e50b6dfab1fc4e80bb502ad50049d774c63175293591`. It differs from the checked source by three comment lines at the top, the label on every page, the notice on page 1, the section "Provenance of this text" and the document data. In addition: the paragraphs on related results, which rested on unposted notes and included an example for the theorem on the i.i.d. question, are removed, and the citations of the second reference follow the numbering of its arXiv version.

The report covered several notes of the same project. The sections and table rows on the other notes, the file records, and the column of the table that links to the detailed calculations are omitted. One name is written as the surname of the cited author. No objection or limit on this text was removed. A later version of this text exists, with the same two theorems and a changed proof; it has not had a check of its whole and is not included.

---

## Statement fidelity

Bou-Rabee's random_piles.tex, lines 1514–1518 and 1529, gives the replacement hypothesis and question

~~~text
The high density assumption, $\E(\eta(0)) > 2 d -1$, was used in two places in the paper. The first was to ensure 
that after stabilizing $\eta$ in a sufficiently large initial domain what is left is close to a recurrent configuration. 
The second was to show that solutions to $\bar{F}_{\eta}(D^2 \bar{v}) \leq 0$ also satisfy $\bar{F}_0(D^2 \bar{v}) \leq 0$.  

For the first usage, we can replace the assumption on $\E(\eta(0))$ by assuming that after toppling in nested volumes and removing an $o(n)$ portion of the boundary $\eta$ is recurrent.  For example, for each $p \in [0,1]$,
~~~

~~~text
This still leaves unaddressed sandpiles with $\E(\eta(0)) \in [d, 2d-1]$ which are not stabilizable, but also not close to a recurrent configuration. We believe, but cannot prove, that all such sandpiles have odometer functions with subquadratic growth.  See Figure \ref{fig_percolation} for an example of what could be such a sandpile. 
~~~

The manuscript specifies recurrence of the sink-stabilized larger cube restricted to every fixed relative interior eventually, equivalently after trimming a layer of sublinear thickness. It uses finite pointwise limits of sink odometers for infinite stabilizability and the global maximum of the open odometer of the truncated pile for subquadratic growth. This is a precise version of the question as invited by the brief. The implication also works with open stabilized cutoff cubes for the recurrence test. The example permits negative initial heights, consistent with the integer-valued source statement (line 47). The Bernoulli 0/4 candidate with p=0.528 in the figure is not classified. Its mean under that interpretation is 2.112, despite the 2.122 printed in line 1509.

## Subquadratic implication — VERIFIED

Theorem 1 of subquadratic.tex answers the precise i.i.d. version and follows from Theorem 2. The latter needs neither the assumption of nonstabilizability nor the intermediate mean. This does not assert that subquadratic growth forces failure of recurrence.

## Ergodic dichotomy — VERIFIED

Theorem 2 holds for bounded stationary ergodic integer fields in every d≥2. I checked the ergodic theorem on off-center cubes, the signed stabilization arguments and the two different uses of the mean inequality. The integer tilt produces a genuine O(R) error, harmless after the face slicing. The simultaneous claim follows on a single event for rational cubes.

## Step table

Locations refer to the lines of the checked source.

| Location | Step | Method |
|---|---|---|
| subquadratic.tex 62–110 | Source conventions | cited result with hypotheses checked |
| subquadratic.tex 111–118 | Trimming | re-derived in full in writing |
| subquadratic.tex 208–221 | Stabilization and exhaustion | re-derived in full in writing |
| subquadratic.tex 222–246 | Last topplings, support and termination | re-derived in full in writing |
| subquadratic.tex 248–263 | Burning and reachability | re-derived in full in writing |
| subquadratic.tex 265–271 | Invariance | re-derived in full in writing |
| subquadratic.tex 278–285,583–595 | Lemma 3, stopped walk | re-derived in full in writing |
| subquadratic.tex 596–620 | Lemma 3, lower kernel | re-derived in full in writing |
| subquadratic.tex 288–319 | Slope functional | re-derived in full in writing |
| subquadratic.tex 320–354 | Lemma 4, ergodic theorem | cited result with hypotheses checked |
| subquadratic.tex 356–377 | Lemma 4, lattice sandwich and saturation | re-derived in full in writing |
| subquadratic.tex 384–405 | Lemma 5, comparison | re-derived in full in writing |
| subquadratic.tex 407–425 | Lemma 5, diameter of slopes | re-derived in full in writing |
| subquadratic.tex 426–447 | Lemma 5, face slices | re-derived in full in writing |
| subquadratic.tex 449–457 | Rounding scale | re-derived in full in writing |
| subquadratic.tex 459–486 | Proposition 6 | re-derived in full in writing |
| subquadratic.tex 489–509 | Proposition 7, confining high values | re-derived in full in writing |
| subquadratic.tex 511–521 | Proposition 7, many contacts | re-derived in full in writing |
| subquadratic.tex 523–538 | Proposition 7, excluding nearby zeros | re-derived in full in writing |
| subquadratic.tex 540–562 | Proposition 7, simultaneous open conclusion | re-derived in full in writing |
| subquadratic.tex 135–164,564–574 | Theorem 2 | re-derived in full in writing |
| subquadratic.tex 120–130,574–579 | Theorem 1 | re-derived in full in writing |
