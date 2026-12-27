# Data and programs for interval-onset

These files check the two numerical bounds in [interval-onset](../interval-onset.pdf), Section 6: the sleep rate at which the avoiding density first equals one is larger than 0.19 and smaller than 0.29. All calculations use integers. The programs were written by an AI agent.

- `prices.txt`: the 20,000 weighted lists used for the upper bound. Its SHA-256 is `d2963188b9df107723b6da779ebc2b6dc75818aa47bc19e0735a61777746d546`.
- `price_upper.cpp` and `check_prices.cpp`: two separate programs that check the upper bound from `prices.txt`.
- `low19_exact.cpp`: checks the lower bound. It needs the Boost library.

```
g++ -std=c++17 -O3 price_upper.cpp -o price_upper && ./price_upper < prices.txt
g++ -std=c++17 -O3 check_prices.cpp -o check_prices && ./check_prices < prices.txt
g++ -std=c++17 -O3 low19_exact.cpp -o low19_exact && ./low19_exact
```

Each program takes several minutes and says at the end whether the strict bound holds.
