# Milnor K_2 Symbol-Length Lower Bound on Complex Function Fields and Generic Matrix Rank

**Author:** Tyler Wildberger (ORCID: `0009-0004-8896-0539`)

Stock-`Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) **Lean `v4.36.0`** formalization (`0 sorry` outside `Challenge.lean` stubs, `0 native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`).

- **`SymbolLengthMilnorKTheory.symbol_length_problem.variants.degree_two_ge` (Becher–Hoffmann 2004, Prop. 4.5):** Proves `m - 1 <= k` for every bound `k` on the symbol length of `K^M_2(C(x_1, ..., x_m))/p` across all `m >= 1` and all primes `p` (including `p = 2`).
- **`Arxiv.«0805.3777».isGenericRank_matrix` (Friedland 2012):** Proves `IsGenericRank [m, n] (min m n)` for complex `m x n` 2-tensors (`Holor C [m, n]`).

## Build & Multi-Kernel Verification

```bash
lake exe cache get
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
```
