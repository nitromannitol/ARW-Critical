from pathlib import Path
import re
old=Path('obj/body4')
files=sorted(old.glob('[0-9][0-9]-*.tex'))
s={f.name:f.read_text() for f in files}
def change(a,b):
    used=False
    for n in s:
        if a in s[n]:
            used=True
            s[n]=s[n].replace(a,b)
    if not used: print('miss',a)
for x in r'''
How far can the activity spread? We show that for every positive sleep rate, in all sufficiently high dimensions, the probability of reaching arbitrarily far is comparable to the excess density above a threshold strictly below one.|In one dimension a single particle can sustain activity at sufficiently high density. We show that for every positive sleep rate, in all sufficiently high dimensions, there is a threshold strictly below one. Just above it, the probability of reaching every distance is comparable to the excess density.
In one dimension~\citet*[Theorem 1.2]{BHS} proved that for almost every such initial configuration above the critical density for the system started with all particles active, there is positive probability of nonfixation.|In one dimension~\citet*[Theorem 1.2]{BHS} proved that when~$\rho$ is strictly between the critical density for the system started with all particles active and one, almost every such initial configuration gives positive probability of nonfixation.
we use the site instructions|we use the site instructions
in the proof of Theorem~1.3 of~\citet*{Hut}|of~\citet[proof of Theorem 1.3]{Hut}
Apply the relative entropy chain rule~\citep[equation (4.1)]{Lac}|Apply the relative entropy chain rule as stated by~\citet*[equation (4.1)]{Lac}
the event inequality~\citep[equation (3.2)]{Hut}|the event inequality of~\citet[equation (3.2)]{Hut}
by the Galton--Watson extinction formula~\citep[Corollary 5.3]{LP}.|by the Galton--Watson extinction formula, see for example~\citet*[Corollary 5.3]{LP}.
by the bounded difference inequality~\citep[Theorem 13.2]{LP}.|by the Hoeffding--Azuma inequality, see for example~\citet[Theorem 13.2]{LP}.
, using~\citet*[Theorem 7.16]{LP}.|, see for example~\citet[Theorem 7.16]{LP}.
Indeed use a maximal coupling conditionally at each draw~\citep*[Definition 1]{ART}.|Indeed use the maximal coupling of~\citet*[Definition 1]{ART} conditionally at each draw.
the chain rule~\citep[equation (4.1)]{Lac}|the chain rule in~\citet[equation (4.1)]{Lac}
the Hoeffding--Azuma inequality~\citep[Theorem 13.2]{LP} to the first~$v$ centered increments stopped at termination.|the Hoeffding--Azuma inequality to the first~$v$ centered increments stopped at termination, see for example~\citet[Theorem 13.2]{LP}.
by Ville's inequality~\citep*[Lemma 1]{HRMS}.|by Ville's inequality as stated by~\citet*[Lemma 1]{HRMS}.
It is important that its coefficients are the same as without the bounds on departures.|We use the coefficients computed without bounds on departures.
One important consequence of~\eqref{eq:Dmean} is exact. Let|To express the signed mean directly in terms of the visit probabilities, let
The use of a translate in~\eqref{eq:omit} is important. Since the starts are distinct, we have|In~\eqref{eq:omit} the distinct starts give
Take the jump test in breadth-first order.|Process the jump from~$i$ and its consequences in breadth-first order.
an independent jump test run to completion|an independent continuation after a jump run to completion
in the jump test and continue|after the jump and continue
in the entire jump test from~$j$|during the continuation after a jump from~$j$
on a jump test indicates|on the continuation after a jump indicates
In one jump test with~$i$ absorbing evaluate|After one jump with~$i$ absorbing evaluate
the jump test can explore many sites|the continuation after a jump can explore many sites
the independent jump tests at this point|the independent continuations after a jump at this point
a fourth-difference error|an error involving fourth differences
the forbidden-hit indicators|the indicators of deliveries to forbidden sites
the disjoint-interval bound|the bound for disjoint intervals
the one-position bound of Lemma~\ref{le:coeff} at~$i$|the coefficient bound~\eqref{eq:slot} at~$i$
on the large-size event|on the event of reaching the interruption threshold
Call the maximum of just the parent and earlier-vertex terms|Denote the maximum of the terms from the parent and earlier vertices by
the high-rank endpoint|the endpoint if its rank is large
If a high-rank endpoint still needs its ball|If the endpoint has large rank and still needs its ball
the one-center moment~\eqref{eq:chargecenter}|the moment at one site in~\eqref{eq:chargecenter}
before reading any data there|before reading data there
any two using|each pair using
each pair using disjoint coordinate sets have|each pair using disjoint coordinate sets has
fix any integer|fix an integer
any particular|a given
At any other position|At each other position
allow any prescribed|allow arbitrary prescribed
for any integer|for every integer
with any factors|with an arbitrary subset of the factors
Split any open|Split each open
Include any extra|Include the extra
they do not require any spatial regularity of~$F$|they require no spatial regularity of~$F$
keeps any further|keeps all further
The occurrence of any forbidden|The occurrence of a forbidden
conditional on any history|conditional on each history
and any~$0<\gamma_0|and~$0<\gamma_0
before any estimates|before estimates
Discard any term|Discard each term
At any substitution|At each substitution
between any two labels|between two given labels
any one specified|one specified
without making any assumptions|without assumptions
the maximum absolute value of any second coordinate difference|the maximum absolute value over all second coordinate differences
smaller than any fixed|smaller than every fixed
multiplied by any fixed|multiplied by a fixed
Take any stopping history|Take a stopping history
At any specified|At each specified
for any visit|for each visit
at any vertex|at each vertex
to any unused|to unused
use any site|use a given site
the data at any of their sites|data at their sites
by any disagreement|by a given disagreement
over any such|over each such
Indeed any earlier|Indeed an earlier
before any of its new data are read|before its new data are read
before any changes of law|before changes of law
with any deterministic|with fixed deterministic
after any forbidden|after each forbidden
nor any data|nor data
any nonzero difference|a nonzero difference
on any retained arrival|on a retained arrival
or any difference in retention|or a difference in retention
not evaluating any of the emissions|evaluating none of the emissions
with any~$\nf{1}{N}|with~$\nf{1}{N}
become smaller by any fixed power of~$D^{-1}$ if|gain each prescribed fixed power of~$D^{-1}$ when
any fixed number chosen|an arbitrary fixed number chosen
at any displayed component|at a displayed component
to any one additional mark|to one additional mark
using any part|using a part
for any of the exponents|for each of the exponents
do not add any factors|add no factors
by any prescribed~$D^{-M}$|by a prescribed~$D^{-M}$
and any departure choice|and a departure choice
increased by any fixed|increased by the fixed
steps of any procedure|steps of a procedure
bounded by any fixed polynomial|bounded by a fixed polynomial
and any prescribed list|and each prescribed list
with any fixed displacement|with a fixed displacement
Draw any auxiliary|Draw auxiliary
event of any disclosure|event of at least one disclosure
over any~$t^{C d}$ prescribed choices|over a prescribed collection of at most~$t^{C d}$ choices
without any restriction|without a restriction
in any portion|in a given portion
Then the value~$U$ cannot have been attained at any retained occurrence.|Then no retained occurrence attained~$U$.
and any~$C_3\geq|and every~$C_3\geq
use any maximum displacement|use an arbitrary maximum displacement
at any prefix|at each initial segment of the exploration
up to any fixed|up to each fixed
Any prescribed finite|Each prescribed finite
on any of the indicated violations|on each of the indicated violations
does not require any exceptional event of just the fixed radius|requires no exception at the fixed radius alone
the radius of any of the covering large balls|the radius of each covering large ball
At any site|At each site
On any other annulus|On each other annulus
enlarge any large radius|enlarge each large radius
At any later use|At each later use
at any time.|at some time.
including any specified|including the specified
between any two positions|between two positions
counting any trial producing that vertex|including the trial producing that vertex when there is one
for any nonnegative|for every nonnegative
from any earlier vertex|from an earlier vertex
the trial started by the parent, if any, and trials after creation of the child|the trial started by the parent when there is one and the trials after creation of the child
before moving any weights|before moving weights
At any fixed site|At each fixed site
and any discrepancy|and each discrepancy
Take any sufficiently large|Take a sufficiently large
requesting any further|requesting further
before any fixed|before fixed
allow any larger fixed|allow every larger fixed
probability of success in any of these tests|probability of success in at least one such test
Exclude also any success of a test of larger radius|Exclude also the event that a test of larger radius succeeds
less than any fixed|less than every fixed
Any component after|Each component after
at the entrance to any component|at the entrance to each component
if any site newly reached in a group lies in the final component of zero, so does the initiating source|if a site newly reached in a group lies in the final component of zero, then so does the initiating source
It cannot use any final bridge.|This path uses no final bridge.
groups contributing any new site|groups contributing a new site
'''.strip().splitlines():
    change(*x.split('|'))
for n in s:
    if not n.startswith('01'):
        s[n]=re.sub(r'\\citet\*(?=\[[^\]]*\]\{(?:MS|RS|Rol|ST)\})',r'\\citet',s[n])
    s[n]=re.sub(r'(?<=\S) (?=\\(?:eqref|ref|cite))','~',s[n])
    Path(n).write_text(s[n])

