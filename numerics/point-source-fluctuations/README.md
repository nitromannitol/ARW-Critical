# Fluctuations of the point-source shape: simulations

These simulations test [conjecture 1](../../CONJECTURES.md#1-fluctuations-of-the-point-source-shape): how much the set of sites visited by activated random walk from a point source fluctuates around a ball, in dimensions 2, 3 and 4. They were started on 14 December 2026. The results so far are below; the runs in dimension two are still going.

## The model and the code

$n$ active particles start at the origin of $\mathbb Z^d$. In the sitewise representation, a site with one active particle uses an instruction that is "sleep" with probability $q=\lambda/(1+\lambda)$ and otherwise a jump to a uniform neighbor; a site with two or more particles sends one to a uniform neighbor; an arriving particle wakes a sleeper. The run ends when every site is empty or holds one sleeping particle. $q=1$ is internal DLA, used as a check against known results.

- `arw_ps.c`: the sequential simulator (C, one core per run).
- `arw_ps_gpu.cu`: the GPU simulator (CUDA). It works in rounds: a site with one active particle uses one instruction, a site with $k\ge2$ particles sends $k-1$ of them, and all sleeps of a round are taken before all its jumps. This is a legal order of topplings, so by the abelian property the final configuration has the same law as in the sequential simulator. The two agree within statistical error over 64 samples each at $n=2^{14}$, $q=1/2$.
- `measure.h`: the measurements, shared by both.
- `run_d2.sh`, `run_cpu.sh`: the runs below. `watchdog.sh` pauses the GPU runs if the machine gets hot.
- `data/`: one file per dimension and $q$, one line per run. `analyze.py` makes the tables below from it: `python3 analyze.py data/*.txt`.

Build with `cc -O3 -march=native -o arw_ps arw_ps.c -lm` and `nvcc -O3 -arch=sm_75 -o arw_ps_gpu arw_ps_gpu.cu`. Run `./arw_ps d n q seed` or `./arw_ps_gpu d n q seed batch`.

## What is measured

Each run prints one line: `d n q seed V r_vol r_in r_out bmean bstd nb holes topplings`, and in dimension two 16 Fourier coefficients of the boundary.

- `V`: the number of visited sites, and `r_vol` the radius of the ball of volume `V`.
- `r_in`: the distance from the origin to the nearest site outside the cluster and connected to infinity. `r_out`: the largest distance of a visited site.
- `bmean`, `bstd`: the mean and standard deviation of the distance to the origin over the outer boundary (visited sites next to the outside), and `nb` its size.
- `holes`: unvisited sites enclosed by the cluster.

## Runs

| Dimension | $q$ | $n$ | Machine | Status |
|---|---|---|---|---|
| 2 | 1/2, then 1 | $2^{10}$ to $2^{20}$ | GPU | finished |
| 2 | 1/3 | $2^{10}$ to $2^{20}$ | GPU | finished |
| 3 | 1/2, 1/3, 1 | $2^{10}$ to $2^{22}$ | CPU | finished |
| 4 | 1/2, 1/3, 1 | $2^{10}$ to $2^{22}$ | CPU | finished |
| 2; 3 and 4 | 1/2, 1 | $2^{21}$ to $2^{24}$; $2^{23}$ to $2^{26}$ | GPU, fast exact simulator | running; $2^{21}$ and $2^{22}$ in dimension two finished (files `fast-*.txt`) |

## Results so far (15 December 2026)

All quantities are averages over the samples. $n/V$ is the density of particles in the cluster, which tends to the critical density. The gap $r_{out}-r_{in}$ is shown with its standard error.

| d | q | n | samples | n/V | r_vol | r_out - r_in | r_out - r_vol | r_vol - r_in | boundary sd |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 1/3 | 2^10 | 256 | 0.4769 | 26.1 | 6.72 ± 0.07 | 3.94 | 2.78 | 1.429 |
| 2 | 1/3 | 2^12 | 256 | 0.4871 | 51.7 | 8.08 ± 0.08 | 4.65 | 3.43 | 1.542 |
| 2 | 1/3 | 2^14 | 256 | 0.4933 | 102.8 | 9.34 ± 0.08 | 5.38 | 3.96 | 1.628 |
| 2 | 1/3 | 2^16 | 128 | 0.4968 | 204.9 | 10.43 ± 0.09 | 5.91 | 4.52 | 1.693 |
| 2 | 1/3 | 2^18 | 64 | 0.4989 | 409.0 | 11.77 ± 0.17 | 6.74 | 5.04 | 1.775 |
| 2 | 1/3 | 2^20 | 16 | 0.5000 | 817.0 | 13.20 ± 0.39 | 7.61 | 5.59 | 1.801 |
| 2 | 1/2 | 2^10 | 256 | 0.6447 | 22.5 | 5.31 ± 0.05 | 3.04 | 2.28 | 1.175 |
| 2 | 1/2 | 2^12 | 256 | 0.6558 | 44.6 | 6.26 ± 0.05 | 3.54 | 2.72 | 1.253 |
| 2 | 1/2 | 2^14 | 256 | 0.6629 | 88.7 | 7.20 ± 0.06 | 4.03 | 3.17 | 1.313 |
| 2 | 1/2 | 2^16 | 128 | 0.6668 | 176.9 | 8.21 ± 0.08 | 4.58 | 3.63 | 1.390 |
| 2 | 1/2 | 2^18 | 64 | 0.6690 | 353.2 | 9.41 ± 0.11 | 5.28 | 4.12 | 1.458 |
| 2 | 1/2 | 2^20 | 16 | 0.6703 | 705.7 | 10.72 ± 0.26 | 5.97 | 4.75 | 1.542 |
| 2 | 1/2 | 2^21 | 16 | 0.6707 | 997.7 | 10.89 ± 0.21 | 6.15 | 4.74 | 1.523 |
| 2 | 1/2 | 2^22 | 16 | 0.6710 | 1410.6 | 10.87 ± 0.12 | 5.90 | 4.97 | 1.589 |
| 2 | 1 (IDLA) | 2^10 | 256 | 1.0000 | 18.1 | 3.15 ± 0.04 | 1.61 | 1.54 | 0.817 |
| 2 | 1 (IDLA) | 2^12 | 256 | 1.0000 | 36.1 | 3.86 ± 0.03 | 1.97 | 1.89 | 0.871 |
| 2 | 1 (IDLA) | 2^14 | 256 | 1.0000 | 72.2 | 4.56 ± 0.03 | 2.34 | 2.22 | 0.934 |
| 2 | 1 (IDLA) | 2^16 | 128 | 1.0000 | 144.4 | 5.33 ± 0.05 | 2.69 | 2.64 | 1.006 |
| 2 | 1 (IDLA) | 2^18 | 64 | 1.0000 | 288.9 | 6.00 ± 0.08 | 2.99 | 3.01 | 1.045 |
| 2 | 1 (IDLA) | 2^20 | 16 | 1.0000 | 577.7 | 6.75 ± 0.12 | 3.47 | 3.28 | 1.096 |
| 2 | 1 (IDLA) | 2^21 | 16 | 1.0000 | 817.0 | 7.08 ± 0.11 | 3.46 | 3.62 | 1.144 |
| 2 | 1 (IDLA) | 2^22 | 16 | 1.0000 | 1155.5 | 7.43 ± 0.15 | 3.70 | 3.73 | 1.135 |
| 3 | 1/3 | 2^10 | 200 | 0.3934 | 8.5 | 5.92 ± 0.06 | 3.99 | 1.94 | 0.977 |
| 3 | 1/3 | 2^12 | 200 | 0.3986 | 13.5 | 6.58 ± 0.06 | 4.38 | 2.20 | 0.988 |
| 3 | 1/3 | 2^14 | 200 | 0.4028 | 21.3 | 7.59 ± 0.06 | 5.14 | 2.45 | 1.003 |
| 3 | 1/3 | 2^16 | 200 | 0.4054 | 33.8 | 8.27 ± 0.06 | 5.63 | 2.64 | 1.006 |
| 3 | 1/3 | 2^18 | 100 | 0.4074 | 53.6 | 9.22 ± 0.10 | 6.34 | 2.88 | 1.010 |
| 3 | 1/3 | 2^20 | 40 | 0.4087 | 84.9 | 9.84 ± 0.14 | 6.82 | 3.03 | 1.013 |
| 3 | 1/3 | 2^22 | 16 | 0.4096 | 134.7 | 10.83 ± 0.30 | 7.67 | 3.15 | 1.016 |
| 3 | 1/2 | 2^10 | 200 | 0.5608 | 7.6 | 4.50 ± 0.05 | 2.96 | 1.55 | 0.800 |
| 3 | 1/2 | 2^12 | 200 | 0.5676 | 12.0 | 5.15 ± 0.05 | 3.35 | 1.81 | 0.810 |
| 3 | 1/2 | 2^14 | 200 | 0.5723 | 19.0 | 5.73 ± 0.04 | 3.71 | 2.02 | 0.816 |
| 3 | 1/2 | 2^16 | 200 | 0.5758 | 30.1 | 6.36 ± 0.04 | 4.16 | 2.20 | 0.823 |
| 3 | 1/2 | 2^18 | 100 | 0.5783 | 47.7 | 7.01 ± 0.07 | 4.63 | 2.38 | 0.827 |
| 3 | 1/2 | 2^20 | 40 | 0.5798 | 75.6 | 7.52 ± 0.11 | 5.01 | 2.51 | 0.830 |
| 3 | 1/2 | 2^22 | 16 | 0.5809 | 119.9 | 7.93 ± 0.14 | 5.27 | 2.66 | 0.833 |
| 3 | 1 (IDLA) | 2^10 | 200 | 1.0000 | 6.3 | 2.36 ± 0.02 | 1.30 | 1.06 | 0.547 |
| 3 | 1 (IDLA) | 2^12 | 200 | 1.0000 | 9.9 | 2.77 ± 0.02 | 1.50 | 1.27 | 0.557 |
| 3 | 1 (IDLA) | 2^14 | 200 | 1.0000 | 15.8 | 3.13 ± 0.02 | 1.70 | 1.43 | 0.565 |
| 3 | 1 (IDLA) | 2^16 | 200 | 1.0000 | 25.0 | 3.40 ± 0.02 | 1.83 | 1.57 | 0.571 |
| 3 | 1 (IDLA) | 2^18 | 100 | 1.0000 | 39.7 | 3.73 ± 0.03 | 2.02 | 1.71 | 0.576 |
| 3 | 1 (IDLA) | 2^20 | 40 | 1.0000 | 63.0 | 3.95 ± 0.03 | 2.13 | 1.82 | 0.578 |
| 3 | 1 (IDLA) | 2^22 | 16 | 1.0000 | 100.0 | 4.35 ± 0.07 | 2.41 | 1.93 | 0.581 |
| 4 | 1/3 | 2^10 | 200 | 0.3667 | 4.9 | 5.41 ± 0.06 | 3.96 | 1.45 | 0.840 |
| 4 | 1/3 | 2^12 | 200 | 0.3698 | 6.9 | 6.10 ± 0.05 | 4.41 | 1.70 | 0.832 |
| 4 | 1/3 | 2^14 | 200 | 0.3721 | 9.7 | 6.92 ± 0.05 | 5.02 | 1.91 | 0.835 |
| 4 | 1/3 | 2^16 | 200 | 0.3735 | 13.7 | 7.66 ± 0.05 | 5.57 | 2.09 | 0.834 |
| 4 | 1/3 | 2^18 | 100 | 0.3750 | 19.4 | 8.26 ± 0.06 | 6.01 | 2.25 | 0.833 |
| 4 | 1/3 | 2^20 | 40 | 0.3760 | 27.4 | 8.97 ± 0.10 | 6.56 | 2.41 | 0.832 |
| 4 | 1/3 | 2^22 | 16 | 0.3768 | 38.8 | 9.64 ± 0.16 | 7.13 | 2.52 | 0.832 |
| 4 | 1/2 | 2^10 | 200 | 0.5347 | 4.4 | 4.07 ± 0.04 | 2.86 | 1.21 | 0.677 |
| 4 | 1/2 | 2^12 | 200 | 0.5380 | 6.3 | 4.67 ± 0.04 | 3.28 | 1.39 | 0.679 |
| 4 | 1/2 | 2^14 | 200 | 0.5405 | 8.9 | 5.30 ± 0.04 | 3.69 | 1.61 | 0.682 |
| 4 | 1/2 | 2^16 | 200 | 0.5427 | 12.5 | 5.84 ± 0.04 | 4.10 | 1.74 | 0.682 |
| 4 | 1/2 | 2^18 | 100 | 0.5443 | 17.7 | 6.38 ± 0.06 | 4.50 | 1.88 | 0.684 |
| 4 | 1/2 | 2^20 | 40 | 0.5458 | 25.0 | 6.78 ± 0.07 | 4.77 | 2.01 | 0.684 |
| 4 | 1/2 | 2^22 | 16 | 0.5468 | 35.3 | 7.38 ± 0.10 | 5.27 | 2.11 | 0.684 |
| 4 | 1 (IDLA) | 2^10 | 200 | 1.0000 | 3.8 | 2.11 ± 0.02 | 1.30 | 0.81 | 0.459 |
| 4 | 1 (IDLA) | 2^12 | 200 | 1.0000 | 5.4 | 2.41 ± 0.02 | 1.42 | 1.00 | 0.469 |
| 4 | 1 (IDLA) | 2^14 | 200 | 1.0000 | 7.6 | 2.76 ± 0.01 | 1.62 | 1.14 | 0.474 |
| 4 | 1 (IDLA) | 2^16 | 200 | 1.0000 | 10.7 | 2.98 ± 0.01 | 1.72 | 1.26 | 0.476 |
| 4 | 1 (IDLA) | 2^18 | 100 | 1.0000 | 15.2 | 3.20 ± 0.02 | 1.85 | 1.35 | 0.480 |
| 4 | 1 (IDLA) | 2^20 | 40 | 1.0000 | 21.5 | 3.46 ± 0.03 | 2.00 | 1.46 | 0.482 |
| 4 | 1 (IDLA) | 2^22 | 16 | 1.0000 | 30.4 | 3.62 ± 0.06 | 2.10 | 1.53 | 0.483 |

To see how the gap grows, the second table fits the larger half of the sizes in each row in two ways: the slope of the gap against $\log r$, where $r$ is `r_vol`, and the exponent $\beta$ in gap $\approx C(\log r)^\beta$. The theorems for internal DLA predict $\beta=1$ in dimension two and $\beta=1/2$ in dimensions three and up, as upper bounds.

| d | q | radius range | gap range | d(gap)/d(log r), larger half of sizes | beta in gap ~ (log r)^beta, larger half |
|---|---|---|---|---|---|
| 2 | 1 (IDLA) | 18 to 1155 | 3.15 to 7.43 | 1.02 | 0.96 |
| 2 | 1/2 | 22 to 1411 | 5.31 to 10.87 | 1.38 | 0.89 |
| 2 | 1/3 | 26 to 817 | 6.72 to 13.20 | 1.87 | 0.94 |
| 3 | 1 (IDLA) | 6 to 100 | 2.36 to 4.35 | 0.64 | 0.63 |
| 3 | 1/2 | 8 to 120 | 4.50 to 7.93 | 1.21 | 0.68 |
| 3 | 1/3 | 9 to 135 | 5.92 to 10.83 | 1.75 | 0.75 |
| 4 | 1 (IDLA) | 4 to 30 | 2.11 to 3.62 | 0.64 | 0.53 |
| 4 | 1/2 | 4 to 35 | 4.07 to 7.38 | 1.48 | 0.66 |
| 4 | 1/3 | 5 to 39 | 5.41 to 9.64 | 1.95 | 0.69 |

What the numbers suggest, as observations only:

- **Dimension two.** For ARW the gap grows like $\log r$, by about 1.4 for each factor $e$ in the radius at $q=1/2$ and 1.9 at $q=1/3$. At $q=1/2$ the slope was 1.6 before the runs at $2^{22}$ were added; the mean gap at $2^{22}$ (10.87 ± 0.12) is about the same as at $2^{21}$ (10.89 ± 0.21), so more sizes are needed. For internal DLA it grows by 1.02, which matches the value $0.528\log N\approx1.06\log r$ that Friedrich and Levine measured up to $N=2^{25}$, a check on the code. So in dimension two ARW has the same order as internal DLA, with a constant about 1.4 times larger at $q=1/2$ and 1.8 times larger at $q=1/3$.
- **Dimensions three and four.** The internal DLA runs fit $\beta$ between 0.5 and 0.65, close to the $\sqrt{\log r}$ of the theorem. The ARW runs grow faster: $\beta$ between 0.65 and 0.75, and slopes two to three times those of internal DLA, larger for smaller $q$.
- **Where the gap is.** In ARW, $r_{out}-r_{vol}$ is about twice $r_{vol}-r_{in}$: the cluster sticks out further than it falls short. For internal DLA the two are closer.
- **The boundary.** The standard deviation of the distance to the origin over the outer boundary grows with $r$ in dimension two and is almost constant in dimensions three and four.

**Which growth law fits.** Fitting the mean gap at all sizes to $a+b\,f(r)$, weighted by the standard errors, gives these values of $\chi^2$ per degree of freedom (about 1 means a good fit; larger means a poor one):

| d | q | $f=\log r$ | $f=\sqrt{\log r}$ | $f=r^{0.2}$ |
|---|---|---|---|---|
| 2 | 1 (IDLA) | 0.2 | 3.6 | 10.6 |
| 2 | 1/2 | 2.5 | 4.7 | 14.8 |
| 2 | 1/3 | 0.8 | 0.9 | 6.0 |
| 3 | 1 (IDLA) | 5.6 | 1.6 | 17.4 |
| 3 | 1/2 | 0.9 | 1.1 | 5.9 |
| 3 | 1/3 | 1.6 | 3.2 | 3.8 |
| 4 | 1 (IDLA) | 7.9 | 2.1 | 18.3 |
| 4 | 1/2 | 2.2 | 0.5 | 8.3 |
| 4 | 1/3 | 1.1 | 0.9 | 4.6 |

Internal DLA picks out $\log r$ in dimension two and $\sqrt{\log r}$ in dimensions three and four, as the theorems say, which is a check on the method. For ARW in dimension two, $\log r$ fits at both values of $q$, $\sqrt{\log r}$ fits poorly at $q=1/2$, and a small power fits poorly at both. A small power fits poorly in dimensions three and four. Dimension three at $q=1/3$ leans to $\log r$, and dimension four leans to $\sqrt{\log r}$, with a constant two to three times that of internal DLA. The fits use only the standard errors and ignore corrections at small $r$, so they show which laws are plausible, not which is right.

These radii are small, especially in dimension four, where $r$ reaches only 39. At these sizes the fits cannot tell $\log r$ apart from a small power of $r$, or from a sum of terms. An exact faster GPU simulator has now been built and checked against the sequential code site by site, up to $2^{24}$ particles, and the larger runs in the table above are under way with it.

Since these runs, [excursions](../../supplementary/point-source/excursions.pdf) proves that at every finite sleep rate the gap is at least a constant times $\log r$ in every dimension two and higher. If that proof is right, the $\sqrt{\log r}$ fits in dimensions three and four reflect the small radii, and the gap there eventually grows like $\log r$. Only the AI agent that wrote it has checked the proof.
