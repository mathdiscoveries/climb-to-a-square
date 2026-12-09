# The Climb to a Square: Structural Dynamics, No Periodic Branch Patterns, and Verification Below $100{,}001^2$

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 5 of 5 proved main results (100%)** and **all 5 of 5 proved abstract claims (100%)** for the square-excess map $T(n) = n + d + 1 = 2n + 1 - \lfloor \sqrt{n} \rfloor^2$ (`98` compared theorems in `Challenge.lean` / `Solution.lean`; `155/155` axiom-audited public declarations in the companion manuscript's verification archive at mathdiscoveries.org, zero `sorry` in `Solution.lean`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion preprint, interactive Lean 4 Proof Blueprint, and verification archive:** https://mathdiscoveries.org/results/climb-to-a-square
- **Author:** Tyler B. Hughes (AI-assisted mathematical research and formalization; unrefereed)

## Highlights

- **Monotonicity, unique door, growing clock, and Brocard shift (`paper_prop1_structure`, `isSquare_step_iff`, `toClock_step`, `conjecture_iff_brocard_hits_sq_add_one_pos`, `twiceStep_eternal_orbit`):** $T(n) > n$ has no cycles, lands on a square iff $n = s(s+1) \mapsto (s+1)^2$, conjugates to the growing clock $(h, m) = (d+1, 2s+1)$, and shifts to Brocard's 1904 walk $W(n) = n + d$ via $T(x) + 1 = W(x + 1)$ off shifted squares, while $W$ and $n + d + 2$ never land from non-squares and $n + 2d$ (OEIS A094766) admits eternal quadratic orbits.
- **Injectivity, chain decomposition, and block census (`paper_prop2_chains_blocks`, `step_injective`, `not_mem_range_step_iff`, `block_exit_conservation`, `landing_sq_injective`):** $T$ is injective with non-images $\{r^2 - 1 : r \ge 1\}$ (matching M. Wenders 2012 / Mathar, OEIS A094761, via $T(n) = W(n) + 1$); exactly $s + 1$ chains traverse block $B_s = [s^2, (s+1)^2)$ with unique even-excess entries and one unique odd-part index, and the induced square-to-next-square map $N$ is injective.
- **One-block law and infinite families (`paper_prop3_exact_families`, `one_block_law`, `family_mersenne`, `family_pow2_sub_two`, `family_deficit_source`):** $s^2 + d$ reaches $(s+1)^2$ iff $(d+1) 2^j = s + 1$ (so $N(t) = t+1 \iff t + 1 = 2^k$), plus exact first landings $N(2^k - 2) = 2^k + 1$ ($2k + 2$ steps) and $(2^k - k)^2 - 1 \to (2^k - 1)^2$ ($k$ steps) for all $k \ge 2$.
- **No eventually periodic branch patterns (`paper_thm4_no_periodic_branch_pattern`, `no_eventually_periodic_block_pattern`, `no_periodic_clock_pattern`, `no_eternal_affine_family`):** Unconditional all-lengths exclusion ($P \ge 1$) of eventually periodic block-doubling exponent sequences and eternal affine families $h = \alpha m + \beta$ along periodic branch patterns.
- **Pure-kernel reflected block-jump verification (`paper_prop5_kernel_verification`, `all_lt_10000_land`, `slow_start_2602`, `slow_start_sq_51`, `example_record_sq_18`):** Zero-`native_decide` kernel certification that every $0 \le n < 10{,}000$ lands, slow start $2{,}602 \to 39{,}252^2$ takes exact $78{,}220$ steps ($51^2$ in $78{,}221$), square start $18^2 \to 1{,}362^2$ takes $2{,}660$ steps, plus worked climbs from $2, 3, 5, 7, 15$, doors $1$–$7$, six timed square landings along the chain from $0$ through $70^2$, and Brocard's first $20$ steps from $7$.

## Verification

```sh
lake build Challenge Solution
```

Conjecture 6 (`ClimbToSquareConjecture`: every $n \ge 0$ eventually reaches a perfect square) remains open. Extended compute-scale censuses below $100{,}001^2$ are separated as external certificates in the companion manuscript. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **OEIS Foundation Inc., Henri Brocard, Emile Mathieu, Richard J. Mathar, Maon Wenders**, *"OEIS A094761: a(n) = n + (n - floor(sqrt(n))^2) (Brocard 1904, Mathieu 1905, Mathar 2009, Wenders 2012, Putnam 1991)"* ([OEIS A094761](https://oeis.org/A094761)) — Documents Brocard's 1904 Question 2837 (and the 1991 Putnam parity non-landing fact) for W(n) = n + d, Mathieu's 1905 statement, Mathar's 2009 conjecture, and Maon Wenders's 2012 proof of the missing values (matching not_mem_range_step_iff under T(n) = W(n) + 1 with 0 additionally missing).
- **OEIS Foundation Inc., Robert Israel**, *"OEIS A094766: Iteration n -> n + 2*(n - floor(sqrt(n))^2) and eternal quadratic trajectories"* ([OEIS A094766](https://oeis.org/A094766)) — Documents R. Israel's eternal quadratic trajectories for n -> n + 2d, independently formalized in twiceStep_eternal_orbit and twiceStep_eternal_never_square as contrast to Theorem 4.
