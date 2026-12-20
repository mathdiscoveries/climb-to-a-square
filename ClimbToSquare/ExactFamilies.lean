/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClimbToSquare.InjectivityAndChains

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Infinite Families, One-Block Law, and Block-Jump Propagation for `ClimbToSquare`

Formalizes the one-block landing criterion and explicit infinite families (Proposition 3 of the
companion paper), plus the block-entry convergence propagation lemma used for the pure-kernel
small-start census:

1. **Inside-block doubling and block-wrap formulas:** exact `step^[j]` and `step^[j + 1]` formulas
   for any clock hand `1 ≤ h ≤ 2s + 1` in block `s`, together with `exists_unique_block_wrap`
   (every hand has a unique wrap exponent `j` with `s + 1 ≤ h * 2^j ≤ 2s + 1`).
2. **The One-Block Law:** `s² + d` lands on `(s + 1)²` iff `(d + 1) * 2^j = s + 1` for
   some `j ≥ 0`. In particular, a square start `t²` lands on `(t + 1)²` iff `t + 1 = 2^j`, and
   every Mersenne start `(2^k - 1)²` (`k ≥ 1`) lands on `(2^k)²` in exactly `k + 1` steps.
   Every block `s` has a unique even-leftover entry (`2k + 1 = oddPart (s + 1)`) that lands on
   `(s + 1)²`.
3. **Two infinite power-of-2 families:**
   - For all `k ≥ 2`, `(2^k - 2)²` first lands on `(2^k + 1)²` in exactly `2k + 2` steps.
   - For all `k ≥ 2`, the source `(2^k - k)² - 1` first lands on `(2^k - 1)²` in exactly `k` steps.
4. **Block-entry landing propagation:** if all `S + 1` even-leftover states in block `S` reach a
   square in `≥ 1` step, then every `n < (S + 1)²` reaches a square in `≥ 1` step.
-/

@[expose] public section

namespace ClimbToSquare

/-! ## Section 1: Inside-Block Doubling and Block-Wrap Formulas -/

/-- While `h * 2^j ≤ 2s + 1`, `j` applications of `step` keep the state in block `s` and multiply
the clock hand `h` by `2^j`, visiting no perfect squares at positive times `1 ≤ i ≤ j`. -/
theorem step_iterate_inside_block (s h j : ℕ) (hh : 1 ≤ h) (hbound : h * 2 ^ j ≤ 2 * s + 1) :
    step^[j] (s * s + (h - 1)) = s * s + (h * 2 ^ j - 1) ∧
      ∀ i, 1 ≤ i → i ≤ j → ¬ IsSquare (step^[i] (s * s + (h - 1))) := by
  induction j with
  | zero =>
    refine ⟨by simp, fun i hi1 hi2 => by omega⟩
  | succ k ih =>
    have hpow : h * 2 ^ (k + 1) = 2 * (h * 2 ^ k) := by ring
    have hk_le : h * 2 ^ k ≤ s := by
      omega
    have hk_pos : 1 ≤ h * 2 ^ k := by
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    rcases ih (by omega) with ⟨hstep_k, hnsq_k⟩
    have hstep_succ : step^[k + 1] (s * s + (h - 1)) = s * s + (h * 2 ^ (k + 1) - 1) := by
      rw [Function.iterate_succ_apply', hstep_k, step_of_lt s (h * 2 ^ k - 1) (by omega)]
      omega
    refine ⟨hstep_succ, fun i hi1 hi2 => ?_⟩
    by_cases hik : i ≤ k
    · exact hnsq_k i hi1 hik
    · have hik' : i = k + 1 := by omega
      subst hik'
      rw [hstep_succ, isSquare_sq_add_iff s (h * 2 ^ (k + 1) - 1) (by omega)]
      omega

/-- **Block-wrap formula:** when `s + 1 ≤ h * 2^j ≤ 2s + 1`, `j + 1` steps take `s² + (h - 1)`
across block `s` to `(s + 1)² + (h * 2^(j + 1) - (2s + 1) - 1)`, hitting no square at `1 ≤ i ≤ j`
and hitting `(s + 1)²` at step `j + 1` if and only if `h * 2^j = s + 1`. -/
theorem step_iterate_wrap_block (s h j : ℕ) (hh : 1 ≤ h)
    (hlo : s + 1 ≤ h * 2 ^ j) (hhi : h * 2 ^ j ≤ 2 * s + 1) :
    step^[j + 1] (s * s + (h - 1)) =
        (s + 1) * (s + 1) + (h * 2 ^ (j + 1) - (2 * s + 1) - 1) ∧
      (∀ i, 1 ≤ i → i ≤ j → ¬ IsSquare (step^[i] (s * s + (h - 1)))) ∧
      (IsSquare (step^[j + 1] (s * s + (h - 1))) ↔ h * 2 ^ j = s + 1) := by
  rcases step_iterate_inside_block s h j hh hhi with ⟨hstep_j, hnsq⟩
  have hpow : h * 2 ^ (j + 1) = 2 * (h * 2 ^ j) := by ring
  have hwrap : step^[j + 1] (s * s + (h - 1)) =
      (s + 1) * (s + 1) + (h * 2 ^ (j + 1) - (2 * s + 1) - 1) := by
    rw [Function.iterate_succ_apply', hstep_j, step_of_ge s (h * 2 ^ j - 1) (by omega) (by omega)]
    omega
  refine ⟨hwrap, hnsq, ?_⟩
  rw [hwrap, isSquare_sq_add_iff (s + 1) (h * 2 ^ (j + 1) - (2 * s + 1) - 1) (by omega)]
  omega

/-- Every valid clock hand `1 ≤ h ≤ 2s + 1` in block `s` has a unique wrap exponent `j` with
`s + 1 ≤ h * 2^j ≤ 2s + 1`. -/
theorem exists_unique_block_wrap (s h : ℕ) (hh : 1 ≤ h) (hle : h ≤ 2 * s + 1) :
    ∃! j : ℕ, s + 1 ≤ h * 2 ^ j ∧ h * 2 ^ j ≤ 2 * s + 1 := by
  have hex : ∃ j : ℕ, s + 1 ≤ h * 2 ^ j := by
    refine ⟨s + 1, ?_⟩
    have hlt : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
    nlinarith
  classical
  let j := Nat.find hex
  have hj_lo : s + 1 ≤ h * 2 ^ j := Nat.find_spec hex
  have hj_hi : h * 2 ^ j ≤ 2 * s + 1 := by
    cases hj0 : j with
    | zero => simpa [hj0] using hle
    | succ k =>
      have hk_lt : k < j := by omega
      have hk_not : ¬ s + 1 ≤ h * 2 ^ k := Nat.find_min hex hk_lt
      have hpow : h * 2 ^ (k + 1) = 2 * (h * 2 ^ k) := by ring
      omega
  refine ⟨j, ⟨hj_lo, hj_hi⟩, ?_⟩
  intro j' ⟨hj'lo, hj'hi⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : 2 ^ (j' + 1) = 2 * 2 ^ j' := by ring
    nlinarith
  · have hpow : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    nlinarith

/-! ## Section 2: The One-Block Law -/

/-- **The One-Block Law:** `s² + d` (`d ≤ 2s`) lands on the very next square `(s + 1)²` if and
only if `(d + 1) * 2^j = s + 1` for some `j : ℕ`. -/
theorem one_block_law (s d : ℕ) (hd : d ≤ 2 * s) :
    (∃ t : ℕ, 1 ≤ t ∧ step^[t] (s * s + d) = (s + 1) * (s + 1)) ↔
      ∃ j : ℕ, (d + 1) * 2 ^ j = s + 1 := by
  constructor
  · rintro ⟨t, ht1, ht_eq⟩
    rcases (exists_unique_block_wrap s (d + 1) (by omega) (by omega)).exists with ⟨j, hjlo, hjhi⟩
    rcases step_iterate_wrap_block s (d + 1) j (by omega) hjlo hjhi with ⟨hwrap, hnsq, hiff⟩
    simp only [Nat.add_sub_cancel] at hwrap hnsq hiff
    have ht_eq_j : t = j + 1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact hnsq t ht1 (by omega) ⟨s + 1, ht_eq.symm⟩
      · have hmono : step^[j + 1] (s * s + d) < step^[t] (s * s + d) :=
          step_iterate_strictMono (s * s + d) hgt
        rw [hwrap, ht_eq] at hmono
        omega
    subst ht_eq_j
    exact ⟨j, hiff.mp ⟨s + 1, ht_eq.symm⟩⟩
  · rintro ⟨j, hj⟩
    rcases step_iterate_wrap_block s (d + 1) j (by omega) (by omega) (by omega) with ⟨hwrap, _, _⟩
    simp only [Nat.add_sub_cancel] at hwrap
    refine ⟨j + 1, by omega, ?_⟩
    rw [hwrap]
    have hpow : (d + 1) * 2 ^ (j + 1) = 2 * ((d + 1) * 2 ^ j) := by ring
    omega

/-- **One-Block Law for Square Starts:** the climb from `t²` lands on `(t + 1)²` if and only if
`t + 1` is a power of `2`. -/
theorem one_block_law_sq (t : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ step^[k] (t * t) = (t + 1) * (t + 1)) ↔
      ∃ j : ℕ, t + 1 = 2 ^ j := by
  have h := one_block_law t 0 (by omega)
  simpa [eq_comm] using h

/-- **Mersenne Square Family (`N(2^k - 1) = 2^k`):** for every `k ≥ 1`, `(2^k - 1)²` first lands
on `(2^k)²` in exactly `k + 1` steps. -/
theorem family_mersenne (k : ℕ) (hk : 1 ≤ k) :
    step^[k + 1] ((2 ^ k - 1) * (2 ^ k - 1)) = 2 ^ k * 2 ^ k ∧
      ∀ i, 1 ≤ i → i < k + 1 → ¬ IsSquare (step^[i] ((2 ^ k - 1) * (2 ^ k - 1))) := by
  set s := 2 ^ k - 1
  have h2k : 2 ≤ 2 ^ k := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have hs1 : s + 1 = 2 ^ k := by omega
  rcases step_iterate_wrap_block s 1 k (le_refl 1) (by omega) (by omega) with ⟨hwrap, hnsq, _⟩
  simp only [Nat.sub_self, Nat.add_zero, one_mul] at hwrap hnsq
  refine ⟨?_, fun i hi1 hi2 => hnsq i hi1 (by omega)⟩
  rw [hwrap, hs1]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hpow]
  omega

/-- Every block `s` has a unique even-leftover entry `s² + 2k` (`k ≤ s`, odd hand `2k + 1`) that
lands on `(s + 1)²` inside block `s` — namely `2k + 1` equals the odd part of `s + 1`. -/
theorem exists_unique_even_entry_landing_in_block (s : ℕ) :
    ∃! k : ℕ, k ≤ s ∧ ∃ j : ℕ, (2 * k + 1) * 2 ^ j = s + 1 := by
  have hex : ∀ m : ℕ, 1 ≤ m → ∃ h j : ℕ, Odd h ∧ h * 2 ^ j = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases heven : m % 2 = 0
      · have hm2 : 1 ≤ m / 2 := by omega
        have hlt : m / 2 < m := by omega
        rcases ih (m / 2) hlt hm2 with ⟨h, j, hodd, hj⟩
        refine ⟨h, j + 1, hodd, ?_⟩
        have hpow : h * 2 ^ (j + 1) = 2 * (h * 2 ^ j) := by ring
        omega
      · exact ⟨m, 0, ⟨m / 2, by omega⟩, by simp⟩
  rcases hex (s + 1) (by omega) with ⟨h, j, ⟨k, rfl⟩, hj⟩
  have hk_le : k ≤ s := by
    have h2j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    nlinarith
  refine ⟨k, ⟨hk_le, ⟨j, hj⟩⟩, ?_⟩
  rintro k' ⟨_, ⟨j', hj'⟩⟩
  have heq : (2 * k' + 1) * 2 ^ j' = (2 * k + 1) * 2 ^ j := hj'.trans hj.symm
  have hj_eq : j' = j := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ j = 2 ^ (j - j') * 2 ^ j' := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have heq' : (2 * k' + 1) * 2 ^ j' = ((2 * k + 1) * 2 ^ (j - j')) * 2 ^ j' := by
        rw [heq, hpow, mul_assoc]
      have hcancel : 2 * k' + 1 = (2 * k + 1) * 2 ^ (j - j') :=
        Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j') heq'
      have h2div : 2 ∣ 2 ^ (j - j') := dvd_pow_self 2 (by omega)
      rcases h2div with ⟨q, hq⟩
      rw [hq] at hcancel
      have hmul : (2 * k + 1) * (2 * q) = 2 * ((2 * k + 1) * q) := by ring
      omega
    · have hpow : 2 ^ j' = 2 ^ (j' - j) * 2 ^ j := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have heq' : ((2 * k' + 1) * 2 ^ (j' - j)) * 2 ^ j = (2 * k + 1) * 2 ^ j := by
        rw [mul_assoc, ← hpow, heq]
      have hcancel : (2 * k' + 1) * 2 ^ (j' - j) = 2 * k + 1 :=
        Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j) heq'
      have h2div : 2 ∣ 2 ^ (j' - j) := dvd_pow_self 2 (by omega)
      rcases h2div with ⟨q, hq⟩
      rw [hq] at hcancel
      have hmul : (2 * k' + 1) * (2 * q) = 2 * ((2 * k' + 1) * q) := by ring
      omega
  rw [hj_eq] at heq
  have hcancel : 2 * k' + 1 = 2 * k + 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos j) heq
  omega

/-! ## Section 3: Two Infinite Power-of-2 Families -/

/-- **Power-of-2 Family I (`N(2^k - 2) = 2^k + 1`):** for every `k ≥ 2`, the climb from
`(2^k - 2)²` first lands on `(2^k + 1)²` after exactly `2k + 2` steps. -/
theorem family_pow2_sub_two (k : ℕ) (hk : 2 ≤ k) :
    step^[2 * k + 2] ((2 ^ k - 2) * (2 ^ k - 2)) = (2 ^ k + 1) * (2 ^ k + 1) ∧
      ∀ i, 1 ≤ i → i < 2 * k + 2 → ¬ IsSquare (step^[i] ((2 ^ k - 2) * (2 ^ k - 2))) := by
  have h2k : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    simpa using this
  have h2km1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  have h2kp1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  set s := 2 ^ k - 2
  have hs1 : s + 1 = 2 ^ k - 1 := by omega
  have hs2 : s + 1 + 1 = 2 ^ k := by omega
  -- Block 1: s = 2^k - 2, hand 1, j = k (k + 1 steps) -> block 2^k - 1, hand 3
  rcases step_iterate_wrap_block s 1 k (le_refl 1) (by omega) (by omega) with ⟨hw1, hnsq1, _⟩
  simp only [Nat.sub_self, Nat.add_zero, one_mul] at hw1 hnsq1
  have hstage1 : step^[k + 1] (s * s) = (s + 1) * (s + 1) + (3 - 1) := by
    rw [hw1, h2kp1]
    omega
  -- Block 2: s + 1 = 2^k - 1, hand 3, j = k - 1 (k steps) -> block 2^k, hand 2^k + 1
  have hlo2 : (s + 1) + 1 ≤ 3 * 2 ^ (k - 1) := by omega
  have hhi2 : 3 * 2 ^ (k - 1) ≤ 2 * (s + 1) + 1 := by omega
  rcases step_iterate_wrap_block (s + 1) 3 (k - 1) (by omega) hlo2 hhi2 with ⟨hw2, hnsq2, _⟩
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hw2
  have hstage2 : step^[k] ((s + 1) * (s + 1) + (3 - 1)) =
      (2 ^ k) * (2 ^ k) + ((2 ^ k + 1) - 1) := by
    rw [hw2, hs2]
    omega
  -- Block 3: 2^k, hand 2^k + 1 (the door!), j = 0 (1 step) -> (2^k + 1)^2
  have hstage3 : step ((2 ^ k) * (2 ^ k) + ((2 ^ k + 1) - 1)) = (2 ^ k + 1) * (2 ^ k + 1) := by
    simpa using step_door (2 ^ k)
  -- Combine the three stages
  have htotal : step^[2 * k + 2] (s * s) = (2 ^ k + 1) * (2 ^ k + 1) := by
    have hsplit : 2 * k + 2 = 1 + (k + (k + 1)) := by omega
    rw [hsplit, Function.iterate_add_apply, Function.iterate_add_apply, hstage1, hstage2]
    simpa using hstage3
  refine ⟨htotal, fun i hi1 hi2 => ?_⟩
  by_cases h1 : i ≤ k
  · exact hnsq1 i hi1 h1
  · by_cases h1eq : i = k + 1
    · subst h1eq
      rw [hstage1, isSquare_sq_add_iff (s + 1) (3 - 1) (by omega)]
      omega
    · by_cases h2 : i ≤ 2 * k
      · have hdiff : i = (i - (k + 1)) + (k + 1) := by omega
        rw [hdiff, Function.iterate_add_apply, hstage1]
        exact hnsq2 (i - (k + 1)) (by omega) (by omega)
      · have h2eq : i = 2 * k + 1 := by omega
        subst h2eq
        have hdiff : 2 * k + 1 = k + (k + 1) := by omega
        rw [hdiff, Function.iterate_add_apply, hstage1, hstage2,
          isSquare_sq_add_iff (2 ^ k) ((2 ^ k + 1) - 1) (by omega)]
        omega

/-- **Power-of-2 Deficit Family II:** for every `k ≥ 2`, the chain source `(2^k - k)² - 1`
first lands on `(2^k - 1)²` at step `k`. In the proof of this compared first-landing theorem,
the intermediate calculation tracks the `k` steps through that first landing: each of those `k`
steps wraps across blocks with deficit `e_j = 2^(j + 1) - 2` for `0 ≤ j < k`, reaching the door
of block `2^k - 2` at step `k - 1` and landing on `(2^k - 1)²` at step `k`. -/
theorem family_deficit_source (k : ℕ) (hk : 2 ≤ k) :
    step^[k] ((2 ^ k - k) * (2 ^ k - k) - 1) = (2 ^ k - 1) * (2 ^ k - 1) ∧
      ∀ i, i < k → ¬ IsSquare (step^[i] ((2 ^ k - k) * (2 ^ k - k) - 1)) := by
  have hk_lt_pow : k + 2 ≤ 2 ^ k := by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 2
      · have : m = 1 := by omega
        subst this; decide
      · have := ih (by omega)
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
  set s0 := 2 ^ k - k - 1
  have hs0_pos : 1 ≤ s0 := by omega
  have hstart : (2 ^ k - k) * (2 ^ k - k) - 1 = s0 * s0 + 2 * s0 := by
    have h1 : 2 ^ k - k = s0 + 1 := by omega
    rw [h1]
    have hsq : (s0 + 1) * (s0 + 1) = s0 * s0 + 2 * s0 + 1 := by ring
    omega
  -- Helper: for all j ≤ k - 1, deficit 2^(j+1) - 2 ≤ s0 + j
  have hdef_le : ∀ j, j ≤ k - 1 → 2 ^ (j + 1) - 2 ≤ s0 + j := by
    intro j hj
    -- Equivalent to 2^(j+1) + (k - 1 - j) ≤ 2^k
    have hkey : ∀ r : ℕ, 2 ^ (j + 1) + r ≤ 2 ^ (j + 1 + r) := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        have hpow : 2 ^ (j + 1 + (r + 1)) = 2 * 2 ^ (j + 1 + r) := by
          rw [show j + 1 + (r + 1) = (j + 1 + r) + 1 by omega]; ring
        have h2j : 2 ≤ 2 ^ (j + 1 + r) := by
          have : 2 ^ 1 ≤ 2 ^ (j + 1 + r) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        omega
    have hspec := hkey (k - 1 - j)
    have hexp : j + 1 + (k - 1 - j) = k := by omega
    rw [hexp] at hspec
    omega
  -- Inductive orbit formula for j ≤ k - 1
  have horbit : ∀ j, j ≤ k - 1 →
      step^[j] (s0 * s0 + 2 * s0) =
        (s0 + j) * (s0 + j) + (2 * (s0 + j) - (2 ^ (j + 1) - 2)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_le : m ≤ k - 1 := by omega
      rw [Function.iterate_succ_apply', ih hm_le]
      set sm := s0 + m
      have hdm_le : 2 ^ (m + 1) - 2 ≤ sm := hdef_le m hm_le
      have h2m : 2 ≤ 2 ^ (m + 1) := by
        have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      rw [step_of_ge sm (2 * sm - (2 ^ (m + 1) - 2)) (by omega) (by omega)]
      have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
      have hsm1 : s0 + (m + 1) = sm + 1 := by omega
      rw [hsm1, hpow]
      omega
  rw [hstart]
  refine ⟨?_, fun i hi => ?_⟩
  · have hlast := horbit (k - 1) (le_refl _)
    have hs_end : s0 + (k - 1) = 2 ^ k - 2 := by omega
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, Function.iterate_succ_apply', hlast]
    have hpow : (k - 1) + 1 = k := by omega
    rw [hs_end, hpow]
    have hdoor_eq : 2 * (2 ^ k - 2) - (2 ^ k - 2) = 2 ^ k - 2 := by omega
    rw [hdoor_eq, step_door]
    have hfin : 2 ^ k - 2 + 1 = 2 ^ k - 1 := by omega
    rw [hfin]
  · have hi_le : i ≤ k - 1 := by omega
    rw [horbit i hi_le, isSquare_sq_add_iff (s0 + i) (2 * (s0 + i) - (2 ^ (i + 1) - 2)) (by omega)]
    have hdef := hdef_le i hi_le
    omega

/-! ## Section 4: Block-Entry Landing Propagation Theorem -/

/-- **Block-Entry Landing Propagation:** if every even-leftover entry `S² + 2k` (`0 ≤ k ≤ S`) of
block `S` reaches a perfect square in `≥ 1` step, then EVERY natural number `n < (S + 1)²`
reaches a perfect square in `≥ 1` step. -/
theorem all_lt_sq_land_of_block_even_land (S : ℕ)
    (hS : ∀ k ≤ S, ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] (S * S + 2 * k))) :
    ∀ n : ℕ, n < (S + 1) * (S + 1) → ∃ u : ℕ, 1 ≤ u ∧ IsSquare (step^[u] n) := by
  intro n hn
  have hsqn_le : Nat.sqrt n ≤ S := by
    have hlo : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hlt : Nat.sqrt n < S + 1 := by nlinarith
    omega
  by_cases hlt : Nat.sqrt n < S
  · -- Subcase A: n starts strictly below block S; find the first time step^[j] n enters block S
    have hex : ∃ j : ℕ, S ≤ Nat.sqrt (step^[j] n) := by
      refine ⟨S * S, ?_⟩
      have hge : n + S * S ≤ step^[S * S] n := le_step_iterate n (S * S)
      have hsq : S ≤ Nat.sqrt (step^[S * S] n) := Nat.le_sqrt.mpr (by omega)
      exact hsq
    classical
    let j := Nat.find hex
    have hj_ge : S ≤ Nat.sqrt (step^[j] n) := Nat.find_spec hex
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have hj0 : j = 0 := by omega
      simp only [hj0, Function.iterate_zero_apply] at hj_ge
      omega
    have hprev_lt : Nat.sqrt (step^[j - 1] n) < S := by
      have := Nat.find_min hex (show j - 1 < j by omega)
      omega
    have hstep_j : step^[j] n = step (step^[j - 1] n) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply']
    have hsq_step_le : Nat.sqrt (step^[j] n) ≤ Nat.sqrt (step^[j - 1] n) + 1 := by
      rw [hstep_j]
      exact sqrt_step_le_succ _
    have hsq_prev : Nat.sqrt (step^[j - 1] n) = S - 1 := by omega
    have hsq_j : Nat.sqrt (step^[j] n) = S := by omega
    -- Since step moved from block S - 1 to block S, leftover of step^[j] n is even!
    set x := step^[j - 1] n
    set dx := leftover x
    have hx_eq : x = (S - 1) * (S - 1) + dx := by rw [← hsq_prev]; exact (sq_add_leftover x).symm
    have hdx_le : dx ≤ 2 * (S - 1) := by rw [← hsq_prev]; exact leftover_le_two_mul_sqrt x
    have hdx_ge : S - 1 ≤ dx := by
      by_contra hdx_lt
      have : Nat.sqrt (step x) = S - 1 := by rw [hx_eq]; exact sqrt_step_of_lt (S - 1) dx (by omega)
      rw [← hstep_j] at this
      omega
    have hfj_eq : step^[j] n = S * S + 2 * (dx - (S - 1)) := by
      rw [hstep_j, hx_eq, step_of_ge (S - 1) dx hdx_ge hdx_le]
      have hS1 : S - 1 + 1 = S := by omega
      rw [hS1]
      omega
    rcases hS (dx - (S - 1)) (by omega) with ⟨t, ht1, hsqt⟩
    refine ⟨t + j, by omega, ?_⟩
    rw [Function.iterate_add_apply, hfj_eq]
    exact hsqt
  · -- Subcase B: n is already in block S
    have hsqn : Nat.sqrt n = S := by omega
    set d := leftover n
    have hn_eq : n = S * S + d := by rw [← hsqn]; exact (sq_add_leftover n).symm
    have hd : d ≤ 2 * S := by rw [← hsqn]; exact leftover_le_two_mul_sqrt n
    rcases inside_block_entry S d hd with ⟨k, hk, i, hi⟩
    rcases hS k hk with ⟨t, ht1, ⟨r, hr⟩⟩
    have hy_gt : S * S < step^[t] (S * S + 2 * k) := by
      have hlt_t := step_iterate_strictMono (S * S + 2 * k) (show 0 < t by omega)
      simp only [Function.iterate_zero_apply] at hlt_t
      omega
    have hr_ge : S + 1 ≤ r := by
      have : S * S < r * r := by rw [hr]; exact hy_gt
      have : S < r := by nlinarith
      omega
    have hni_lt : step^[i] (S * S + 2 * k) < step^[t] (S * S + 2 * k) := by
      rw [hi, ← hn_eq, ← hr]
      have : (S + 1) * (S + 1) ≤ r * r := by nlinarith
      omega
    have hi_lt_t : i < t := by
      by_contra hge
      have hle : t ≤ i := by omega
      rcases lt_or_eq_of_le hle with hlt' | rfl
      · have hst := step_iterate_strictMono (S * S + 2 * k) hlt'
        dsimp only at hst
        omega
      · omega
    refine ⟨t - i, by omega, ⟨r, ?_⟩⟩
    rw [hn_eq, ← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hr

end ClimbToSquare
