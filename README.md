# The Climb to a Square: Structural Dynamics, No Periodic Branch Patterns, and Landing Verification Below 10,000 (Lean 4 Formalization)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/climb-to-a-square
- **Repository:** https://github.com/mathdiscoveries/climb-to-a-square
- **License:** Apache-2.0

## Coverage and Trust Boundary

- **Main claims:** All 5 of 5 proved main results of version 3 (Propositions 1, 2, 3, Theorem 4, and Proposition 5) are proved unconditionally in pure-kernel Lean 4.35 + Mathlib (`34` compared theorems prepared in `comparator.json` — `29` atomic headline theorems plus the `5` complete 1-to-1 proposition/theorem bundles `paper_prop1_structure`, `paper_prop2_chains_blocks`, `paper_prop3_exact_families`, `paper_thm4_no_periodic_branch_pattern`, and `paper_prop5_kernel_verification` covering every numbered clause of Propositions 1–3, Theorem 4, and Proposition 5 — for Palomar Comparator verification against `Challenge.lean` on submission; Comparator verification remains pending, no Comparator report or `Solution.lean` build digest is pinned in the shipped `receipt.json`, and `Solution.lean` and `comparator.json` are excluded from `receipt.json` `inputs_sha256`; `Challenge.lean` intentionally contains `34` `sorry` placeholders for the 34 compared theorems plus `1` proved helper lemma `blockWrapExp_exists` by design, whereas the `ClimbToSquare` implementation library and the `155` public theorems and lemmas explicitly listed in `ClimbToSquare/Verify.lean` pass archived local full-kernel checking with no `sorry`, no `native_decide`, and only the standard axioms `[propext, Classical.choice, Quot.sound]`; `ClimbToSquare/Sanity.lean` holds `35` calibration tests and `24` binder tests — `12` hypothesis-satisfiability witnesses discharging theorem premises and `12` binder-inhabitation checks for unconditional declarations).
- **Open and external statements:** Conjecture 6 remains open: its universal square-landing statement is defined in `Challenge.lean` as `ClimbToSquareConjecture` (every natural number eventually reaches a perfect square) without claiming proof, while its statistical companion conjectures (the `1/x` survival tail and asymptotic density `1/2` of roots omitted from the induced square map) are open statements outside the Lean definition. Proposition 7 (extended external compute-scale censuses below `100,001^2` and empirical `1/x` survival tail) is an external computation not formalized in Lean (the pure-kernel Lean convergence census in Proposition 5 covers all `n < 10,000` plus explicit slow-start witnesses).

## Build and Check

```bash
lake build ClimbToSquare ClimbToSquare.Verify ClimbToSquare.Sanity Challenge Solution
```

## Prior Work and Antecedents

- **OEIS Foundation Inc., Henri Brocard, Emile Mathieu, Richard J. Mathar, Maon Wenders**, *"OEIS A094761: a(n) = n + (n - floor(sqrt(n))^2) (Brocard 1904, Mathieu 1905, Mathar 2009, Wenders 2012, Putnam 1991)"* ([OEIS A094761](https://oeis.org/A094761), [OEIS A094764](https://oeis.org/A094764)) — Documents Brocard's 1904 Question 2837 for W(n) = n + d, Mathieu's 1905 statement, Mathar's 2009 conjecture, and M. Wenders's 2012 proof of the missing values (matching `not_mem_range_step_iff` under T(n) = W(n) + 1 with 0 additionally missing).
- **OEIS Foundation Inc., Robert Israel**, *"OEIS A094766: Iteration n -> n + 2*(n - floor(sqrt(n))^2) and eternal quadratic trajectories"* ([OEIS A094766](https://oeis.org/A094766)) — Documents R. Israel's eternal quadratic trajectories for n -> n + 2d, formalized in `twiceStep_eternal_orbit` and `twiceStep_eternal_never_square` as contrast to Theorem 4.
- **Steven H. Weintraub**, *"An Interesting Recursion"*, *The American Mathematical Monthly* 111 (2004), no. 6, 528–530 ([doi:10.1080/00029890.2004.11920110](https://doi.org/10.1080/00029890.2004.11920110); zbMATH review and archived 2003 preprint read; printed pages 528–530 paywalled and unread) — Studies the family n -> n + r*d for fixed r >= 2.
- **Benoit Cloitre**, *"OEIS A156344: Number of steps to reach a square starting from n and iterating the map: x -> x*ceiling(sqrt(x))/floor(sqrt(x)) or zero if no square is reached"* ([OEIS A156344](https://oeis.org/A156344)) and **OEIS A159016** ([OEIS A159016](https://oeis.org/A159016)) — Related square-hitting iterations for different maps (A156344 uses ordinary rational division from positive integer starts so intermediate iterates may be non-integer rationals, e.g., `5 -> 15/2 -> 45/4 -> 15 -> 20 -> 25`; A159016 iterates `a -> a + floor(sqrt(a))` on integers).
- **Jean-Paul Allouche, Manon Stipulanti, Jia-Yan Yao**, *"Doubling modulo odd integers, generalizations, and unexpected occurrences"* ([arXiv:2504.17564](https://arxiv.org/abs/2504.17564); abstract and metadata read) — Fixed odd-modulus doubling contrast; Proposition 1(3) raises its odd modulus by 2 at each wrap.
- **Jeffrey C. Lagarias**, *"The 3x+1 problem: An annotated bibliography"* ([arXiv:math/0309224](https://arxiv.org/abs/math/0309224), [arXiv:math/0608208](https://arxiv.org/abs/math/0608208)) — Annotated bibliographies searched during prior-work verification.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
