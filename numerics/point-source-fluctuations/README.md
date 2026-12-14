# Fluctuations of the point-source shape: simulations

These simulations test [conjecture 1](../../CONJECTURES.md#1-fluctuations-of-the-point-source-shape): how much the set of sites visited by activated random walk from a point source fluctuates around a ball, in dimensions 2, 3 and 4. They were started on 14 December 2026. Results will be added here as the runs finish.

## The model and the code

$n$ active particles start at the origin of $\mathbb Z^d$. In the sitewise representation, a site with one active particle uses an instruction that is "sleep" with probability $q=\lambda/(1+\lambda)$ and otherwise a jump to a uniform neighbor; a site with two or more particles sends one to a uniform neighbor; an arriving particle wakes a sleeper. The run ends when every site is empty or holds one sleeping particle. $q=1$ is internal DLA, used as a check against known results.

- `arw_ps.c`: the sequential simulator (C, one core per run).
- `arw_ps_gpu.cu`: the GPU simulator (CUDA). It works in rounds: a site with one active particle uses one instruction, a site with $k\ge2$ particles sends $k-1$ of them, and all sleeps of a round are taken before all its jumps. This is a legal order of topplings, so by the abelian property the final configuration has the same law as in the sequential simulator. The two agree within statistical error over 64 samples each at $n=2^{14}$, $q=1/2$.
- `measure.h`: the measurements, shared by both.
- `run_d2.sh`, `run_cpu.sh`: the runs below. `watchdog.sh` pauses the GPU runs if the machine gets hot.

Build with `cc -O3 -march=native -o arw_ps arw_ps.c -lm` and `nvcc -O3 -arch=sm_75 -o arw_ps_gpu arw_ps_gpu.cu`. Run `./arw_ps d n q seed` or `./arw_ps_gpu d n q seed batch`.

## What is measured

Each run prints one line: `d n q seed V r_vol r_in r_out bmean bstd nb holes topplings`, and in dimension two 16 Fourier coefficients of the boundary.

- `V`: the number of visited sites, and `r_vol` the radius of the ball of volume `V`.
- `r_in`: the distance from the origin to the nearest site outside the cluster and connected to infinity. `r_out`: the largest distance of a visited site.
- `bmean`, `bstd`: the mean and standard deviation of the distance to the origin over the outer boundary (visited sites next to the outside), and `nb` its size.
- `holes`: unvisited sites enclosed by the cluster.

## Runs

| Dimension | $q$ | $n$ | Machine |
|---|---|---|---|
| 2 | 1/2, then 1 | $2^{10}$ to $2^{20}$ | GPU |
| 2 | 1/3 | $2^{10}$ to $2^{20}$ | GPU, after the above |
| 3 | 1/2, 1/3, 1 | $2^{10}$ to $2^{22}$ | CPU |
| 4 | 1/2, 1/3, 1 | $2^{10}$ to $2^{22}$ | CPU |
