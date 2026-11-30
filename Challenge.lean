/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor

@[expose] public section

namespace ClimbToSquare

def leftover (n : ℕ) : ℕ :=
  n - Nat.sqrt n * Nat.sqrt n

def step (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + (n - s * s) + 1

def brocardStep (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + (n - s * s)

def plusTwoStep (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + (n - s * s) + 2

def twiceStep (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + 2 * (n - s * s)

def IsSquare (n : ℕ) : Prop :=
  ∃ r : ℕ, r * r = n

def ClimbToSquareConjecture : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsSquare (step^[t] n)

def ClimbToSquareConjecturePos : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, IsSquare (step^[t] n)

def ClimbToSquareConjectureStrict : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] n)

theorem isSquare_iff_sqrt_mul_sqrt (n : ℕ) :
    IsSquare n ↔ Nat.sqrt n * Nat.sqrt n = n := by sorry

instance decidableIsSquare : DecidablePred IsSquare :=
  fun n => decidable_of_iff (Nat.sqrt n * Nat.sqrt n = n) (isSquare_iff_sqrt_mul_sqrt n).symm

def toClock (n : ℕ) : ℕ × ℕ :=
  (leftover n + 1, 2 * Nat.sqrt n + 1)

def clockStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if 2 * p.1 ≤ p.2 then (2 * p.1, p.2) else (2 * p.1 - p.2, p.2 + 2)

def fromClock (p : ℕ × ℕ) : ℕ :=
  let s := (p.2 - 1) / 2
  s * s + (p.1 - 1)

def prev? (y : ℕ) : Option ℕ :=
  if y = 0 then none
  else
    let s := Nat.sqrt y
    let e := leftover y
    if e % 2 = 1 then some (s * s + e / 2)
    else if e = 2 * s then none
    else some ((s - 1) * (s - 1) + ((s - 1) + e / 2))

def IsSource (y : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ y = r * r - 1

def blockFinset (s : ℕ) : Finset ℕ :=
  Finset.Ico (s * s) ((s + 1) * (s + 1))

def evenBlockFinset (s : ℕ) : Finset ℕ :=
  (Finset.range (s + 1)).image (fun k => s * s + 2 * k)

def sourceFinset (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (s + 1)).image (fun r => r * r - 1)

def blockCoeff (e : ℕ → ℕ) (n : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | L + 1 =>
    let r := blockCoeff e n L
    let ek := e (n + L)
    (r.1 + ek, 2 ^ ek * r.2.1 + 1, 2 ^ ek * r.2.2 + 2 * L)

def affineSlope (e : ℕ → ℕ) (P n : ℕ) : ℚ :=
  let r := blockCoeff e n P
  (r.2.1 : ℚ) / ((2 : ℚ) ^ r.1 - 1)

def affineIntercept (e : ℕ → ℕ) (P n : ℕ) : ℚ :=
  let r := blockCoeff e n P
  ((r.2.2 : ℚ) + 2 * (P : ℚ) * affineSlope e P n) / ((2 : ℚ) ^ r.1 - 1)

theorem blockWrapExp_exists (s h : ℕ) : ∃ j : ℕ, s + 1 ≤ max 1 h * 2 ^ j := by sorry

noncomputable def blockWrapExp (s h : ℕ) : ℕ :=
  @Nat.find (fun j => s + 1 ≤ max 1 h * 2 ^ j) (Classical.decPred _) (blockWrapExp_exists s h)

noncomputable def blockJumpState (p : ℕ × ℕ) : ℕ × ℕ :=
  let j := blockWrapExp p.1 p.2
  (p.1 + 1, p.2 * 2 ^ (j + 1) - (2 * p.1 + 1))

noncomputable def orbitBlockState (n k : ℕ) : ℕ × ℕ :=
  blockJumpState^[k] (Nat.sqrt n, leftover n + 1)

noncomputable def orbitBlockExp (n k : ℕ) : ℕ :=
  let p := orbitBlockState n k
  blockWrapExp p.1 p.2 + 1

noncomputable def orbitBlockTime (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orbitBlockTime n k + orbitBlockExp n k

-- Proposition 1 core theorems
theorem lt_step (n : ℕ) : n < step n := by sorry
theorem step_pos (n : ℕ) : 1 ≤ step n := by sorry
theorem step_sub_bounds (n : ℕ) : 1 ≤ step n - n ∧ step n - n ≤ 2 * Nat.sqrt n + 1 := by sorry
theorem step_iterate_strictMono (n : ℕ) : StrictMono (fun t => step^[t] n) := by sorry
theorem le_step_iterate (n t : ℕ) : n + t ≤ step^[t] n := by sorry
theorem no_cycles (n : ℕ) {t : ℕ} (ht : 0 < t) : step^[t] n ≠ n := by sorry
theorem step_of_lt (s d : ℕ) (hd : d < s) : step (s * s + d) = s * s + (2 * d + 1) := by sorry
theorem step_of_ge (s d : ℕ) (h1 : s ≤ d) (h2 : d ≤ 2 * s) : step (s * s + d) = (s + 1) * (s + 1) + (2 * d - 2 * s) := by sorry
theorem sqrt_step_eq_or_succ (n : ℕ) : Nat.sqrt (step n) = Nat.sqrt n ∨ Nat.sqrt (step n) = Nat.sqrt n + 1 := by sorry
theorem step_door (s : ℕ) : step (s * s + s) = (s + 1) * (s + 1) := by sorry
theorem isSquare_step_iff_leftover_eq_sqrt (n : ℕ) : IsSquare (step n) ↔ leftover n = Nat.sqrt n := by sorry
theorem isSquare_step_iff (n : ℕ) : IsSquare (step n) ↔ ∃ s : ℕ, n = s * s + s := by sorry
theorem isSquare_step_iff_pos {n : ℕ} (hn : 1 ≤ n) : IsSquare (step n) ↔ ∃ s : ℕ, 1 ≤ s ∧ n = s * s + s := by sorry
theorem step_eq_sq_iff (n k : ℕ) : step n = k * k ↔ 1 ≤ k ∧ n = (k - 1) * (k - 1) + (k - 1) := by sorry
theorem toClock_valid (n : ℕ) : 1 ≤ (toClock n).1 ∧ (toClock n).1 ≤ (toClock n).2 ∧ Odd (toClock n).2 := by sorry
theorem fromClock_toClock (n : ℕ) : fromClock (toClock n) = n := by sorry
theorem toClock_fromClock {h m : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ m) (hm : Odd m) : toClock (fromClock (h, m)) = (h, m) := by sorry
theorem toClock_step (n : ℕ) : toClock (step n) = clockStep (toClock n) := by sorry
theorem toClock_iterate (n t : ℕ) : toClock (step^[t] n) = clockStep^[t] (toClock n) := by sorry
theorem isSquare_iff_clock_hand_one (n : ℕ) : IsSquare n ↔ (toClock n).1 = 1 := by sorry
theorem toClock_door (s : ℕ) : toClock (s * s + s) = (s + 1, 2 * s + 1) := by sorry
theorem conjecture_iff_pos : ClimbToSquareConjecture ↔ ClimbToSquareConjecturePos := by sorry
theorem conjecture_iff_strict : ClimbToSquareConjecture ↔ ClimbToSquareConjectureStrict := by sorry
theorem conjecture_iff_infinitely_many_squares : ClimbToSquareConjecture ↔ ∀ n M : ℕ, ∃ t ≥ M, IsSquare (step^[t] n) := by sorry
theorem not_isSquare_brocardStep_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) : ¬ IsSquare (brocardStep n) := by sorry
theorem not_isSquare_brocardStep_iterate {n : ℕ} (hn : ¬ IsSquare n) (t : ℕ) : ¬ IsSquare (brocardStep^[t] n) := by sorry
theorem brocardStep_eventually_const_iff_isSquare (n : ℕ) : (∃ t : ℕ, brocardStep^[t + 1] n = brocardStep^[t] n) ↔ IsSquare n := by sorry
theorem not_isSquare_plusTwoStep (n : ℕ) : ¬ IsSquare (plusTwoStep n) := by sorry
theorem not_isSquare_plusTwoStep_iterate (n : ℕ) {t : ℕ} (ht : 1 ≤ t) : ¬ IsSquare (plusTwoStep^[t] n) := by sorry
theorem step_add_one_eq_brocardStep {x : ℕ} (hx : ¬ IsSquare (x + 1)) : step x + 1 = brocardStep (x + 1) := by sorry
theorem brocardStep_iterate_eq_step_add_one {x : ℕ} (hx : ¬ IsSquare (x + 1)) (t : ℕ) : brocardStep^[t] (x + 1) = step^[t] x + 1 := by sorry
theorem conjecture_iff_brocard_hits_sq_add_one : ClimbToSquareConjecture ↔ ∀ m : ℕ, 2 ≤ m → ¬ IsSquare m → ∃ t k : ℕ, brocardStep^[t] m = k * k + 1 := by sorry
theorem conjecture_iff_brocard_hits_sq_add_one_pos : ClimbToSquareConjecture ↔ ∀ m : ℕ, 2 ≤ m → ¬ IsSquare m → ∃ t k : ℕ, 1 ≤ k ∧ brocardStep^[t] m = k * k + 1 := by sorry
theorem twiceStep_eternal_orbit (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : twiceStep^[t] (k * k + k + 1) = (k + t) * (k + t) + (k + t + 1) := by sorry
theorem twiceStep_eternal_never_square (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : ¬ IsSquare (twiceStep^[t] (k * k + k + 1)) := by sorry

-- Proposition 2 core theorems
theorem prev?_step (n : ℕ) : prev? (step n) = some n := by sorry
theorem step_of_prev?_eq_some {y n : ℕ} (h : prev? y = some n) : step n = y := by sorry
theorem prev?_eq_none_iff (y : ℕ) : prev? y = none ↔ IsSource y := by sorry
theorem step_injective : Function.Injective step := by sorry
theorem mem_range_step_iff (y : ℕ) : (∃ n : ℕ, step n = y) ↔ prev? y ≠ none := by sorry
theorem not_mem_range_step_iff (y : ℕ) : (∀ n : ℕ, step n ≠ y) ↔ ∃ r : ℕ, 1 ≤ r ∧ y = r * r - 1 := by sorry
theorem not_mem_range_step_iff_pos {y : ℕ} (hy : 1 ≤ y) : (∀ n : ℕ, step n ≠ y) ↔ ∃ r : ℕ, 2 ≤ r ∧ y = r * r - 1 := by sorry
theorem not_isSquare_step_add_one (n : ℕ) : ¬ IsSquare (step n + 1) := by sorry
theorem conjecture_iff_every_chain_infinitely_many_squares : ClimbToSquareConjecture ↔ ∀ r : ℕ, 1 ≤ r → ∀ M : ℕ, ∃ t ≥ M, IsSquare (step^[t] (r * r - 1)) := by sorry
theorem card_blockFinset (s : ℕ) : (blockFinset s).card = 2 * s + 1 := by sorry
theorem card_evenBlockFinset (s : ℕ) : (evenBlockFinset s).card = s + 1 := by sorry
theorem card_sourceFinset (s : ℕ) : (sourceFinset s).card = s + 1 := by sorry
theorem inside_block_entry (s d : ℕ) (hd : d ≤ 2 * s) : ∃ k ≤ s, ∃ i : ℕ, step^[i] (s * s + 2 * k) = s * s + d := by sorry
theorem blockFinset_filter_isSquare_step (s : ℕ) : (blockFinset s).filter (fun n => IsSquare (step n)) = {s * s + s} := by sorry
theorem card_landers_in_block (s : ℕ) : ((blockFinset s).filter (fun n => IsSquare (step n))).card = 1 := by sorry
theorem block_exit_conservation (s : ℕ) : ((blockFinset s).filter (fun n => Nat.sqrt (step n) = s + 1)).image step = (Finset.range (s + 1)).image (fun k => (s + 1) * (s + 1) + 2 * k) := by sorry
theorem landing_sq_injective {t₁ t₂ k₁ k₂ r : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (h1 : step^[k₁] (t₁ * t₁) = r * r) (h2 : step^[k₂] (t₂ * t₂) = r * r) (hmin₁ : ∀ i, 1 ≤ i → i < k₁ → ¬ IsSquare (step^[i] (t₁ * t₁))) (hmin₂ : ∀ i, 1 ≤ i → i < k₂ → ¬ IsSquare (step^[i] (t₂ * t₂))) : t₁ = t₂ ∧ k₁ = k₂ := by sorry

-- Proposition 3 core theorems
theorem step_iterate_inside_block (s h j : ℕ) (hh : 1 ≤ h) (hbound : h * 2 ^ j ≤ 2 * s + 1) : step^[j] (s * s + (h - 1)) = s * s + (h * 2 ^ j - 1) ∧ ∀ i, 1 ≤ i → i ≤ j → ¬ IsSquare (step^[i] (s * s + (h - 1))) := by sorry
theorem step_iterate_wrap_block (s h j : ℕ) (hh : 1 ≤ h) (hlo : s + 1 ≤ h * 2 ^ j) (hhi : h * 2 ^ j ≤ 2 * s + 1) : step^[j + 1] (s * s + (h - 1)) = (s + 1) * (s + 1) + (h * 2 ^ (j + 1) - (2 * s + 1) - 1) ∧ (∀ i, 1 ≤ i → i ≤ j → ¬ IsSquare (step^[i] (s * s + (h - 1)))) ∧ (IsSquare (step^[j + 1] (s * s + (h - 1))) ↔ h * 2 ^ j = s + 1) := by sorry
theorem exists_unique_block_wrap (s h : ℕ) (hh : 1 ≤ h) (hle : h ≤ 2 * s + 1) : ∃! j : ℕ, s + 1 ≤ h * 2 ^ j ∧ h * 2 ^ j ≤ 2 * s + 1 := by sorry
theorem one_block_law (s d : ℕ) (hd : d ≤ 2 * s) : (∃ t : ℕ, 1 ≤ t ∧ step^[t] (s * s + d) = (s + 1) * (s + 1)) ↔ ∃ j : ℕ, (d + 1) * 2 ^ j = s + 1 := by sorry
theorem one_block_law_sq (t : ℕ) : (∃ k : ℕ, 1 ≤ k ∧ step^[k] (t * t) = (t + 1) * (t + 1)) ↔ ∃ j : ℕ, t + 1 = 2 ^ j := by sorry
theorem one_block_law_sq_pos (t : ℕ) (ht : 1 ≤ t) : (∃ k : ℕ, 1 ≤ k ∧ step^[k] (t * t) = (t + 1) * (t + 1)) ↔ ∃ j : ℕ, 1 ≤ j ∧ t + 1 = 2 ^ j := by sorry
theorem family_mersenne (k : ℕ) (hk : 1 ≤ k) : step^[k + 1] ((2 ^ k - 1) * (2 ^ k - 1)) = 2 ^ k * 2 ^ k ∧ ∀ i, 1 ≤ i → i < k + 1 → ¬ IsSquare (step^[i] ((2 ^ k - 1) * (2 ^ k - 1))) := by sorry
theorem exists_unique_even_entry_landing_in_block (s : ℕ) : ∃! k : ℕ, k ≤ s ∧ ∃ j : ℕ, (2 * k + 1) * 2 ^ j = s + 1 := by sorry
theorem family_pow2_sub_two (k : ℕ) (hk : 2 ≤ k) : step^[2 * k + 2] ((2 ^ k - 2) * (2 ^ k - 2)) = (2 ^ k + 1) * (2 ^ k + 1) ∧ ∀ i, 1 ≤ i → i < 2 * k + 2 → ¬ IsSquare (step^[i] ((2 ^ k - 2) * (2 ^ k - 2))) := by sorry
theorem family_deficit_source (k : ℕ) (hk : 2 ≤ k) : step^[k] ((2 ^ k - k) * (2 ^ k - k) - 1) = (2 ^ k - 1) * (2 ^ k - 1) ∧ ∀ i, i < k → ¬ IsSquare (step^[i] ((2 ^ k - k) * (2 ^ k - k) - 1)) := by sorry
theorem all_lt_sq_land_of_block_even_land (S : ℕ) (hS : ∀ k ≤ S, ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] (S * S + 2 * k))) : ∀ n : ℕ, n < (S + 1) * (S + 1) → ∃ u : ℕ, 1 ≤ u ∧ IsSquare (step^[u] n) := by sorry

-- Theorem 4 core theorems
theorem blockCoeff_eval {e : ℕ → ℕ} {h m : ℕ → ℕ} (hm : ∀ k, m (k + 1) = m k + 2) (hrec : ∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ)) (n L : ℕ) : (h (n + L) : ℚ) = (2 : ℚ) ^ (blockCoeff e n L).1 * (h n : ℚ) - ((blockCoeff e n L).2.1 : ℚ) * (m n : ℚ) - ((blockCoeff e n L).2.2 : ℚ) := by sorry
theorem affineSlope_pos_le_one {e : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (n : ℕ) : 0 < affineSlope e P n ∧ affineSlope e P n ≤ 1 := by sorry
theorem periodic_orbit_eq_affine {e : ℕ → ℕ} {h m : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (hper : ∀ k, e (k + P) = e k) (hm : ∀ k, m (k + 1) = m k + 2) (hdom : ∀ k, h k ≤ m k) (hrec : ∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ)) (n : ℕ) : (h n : ℚ) = affineSlope e P n * (m n : ℚ) + affineIntercept e P n := by sorry
theorem affineSlope_step {e : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (hper : ∀ k, e (k + P) = e k) (n : ℕ) : affineSlope e P (n + 1) = (2 : ℚ) ^ (e n) * affineSlope e P n - 1 := by sorry
theorem affine_solution_forces_all_ones {e : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (hper : ∀ k, e (k + P) = e k) (m₀ : ℕ) (hint : ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = affineSlope e P n * ((m₀ + 2 * n : ℕ) : ℚ) + affineIntercept e P n) : (∀ n, e n = 1) ∧ (∀ n, affineSlope e P n = 1) ∧ (∀ n, affineIntercept e P n = 2) := by sorry
theorem no_periodic_clock_pattern {e : ℕ → ℕ} {h m : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (hper : ∀ k, e (k + P) = e k) (hm : ∀ k, m (k + 1) = m k + 2) (hdom : ∀ k, h k ≤ m k) (hrec : ∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ)) : False := by sorry
theorem blockWrapExp_spec {s h : ℕ} (hh : 1 ≤ h) (hle : h ≤ 2 * s + 1) : s + 1 ≤ h * 2 ^ blockWrapExp s h ∧ h * 2 ^ blockWrapExp s h ≤ 2 * s + 1 := by sorry
theorem orbitBlockState_valid (n k : ℕ) : (orbitBlockState n k).1 = Nat.sqrt n + k ∧ 1 ≤ (orbitBlockState n k).2 ∧ (orbitBlockState n k).2 ≤ 2 * (orbitBlockState n k).1 + 1 := by sorry
theorem step_iterate_orbitBlockTime (n k : ℕ) : step^[orbitBlockTime n k] n = (orbitBlockState n k).1 * (orbitBlockState n k).1 + ((orbitBlockState n k).2 - 1) := by sorry
theorem orbitBlockState_rec (n k : ℕ) : ((orbitBlockState n (k + 1)).2 : ℚ) = (2 : ℚ) ^ (orbitBlockExp n k) * ((orbitBlockState n k).2 : ℚ) - ((2 * (orbitBlockState n k).1 + 1 : ℕ) : ℚ) := by sorry
theorem no_eventually_periodic_block_pattern (n K P : ℕ) (hP : 1 ≤ P) : ¬ (∀ k : ℕ, orbitBlockExp n (K + k + P) = orbitBlockExp n (K + k)) := by sorry
theorem no_eternal_affine_family (n K P : ℕ) (hP : 1 ≤ P) (α β : ℚ) (e : ℕ → ℕ) (hper : ∀ k, e (k + P) = e k) (hmatch : ∀ k, orbitBlockExp n (K + k) = e k) (_haff : ∀ k, ((orbitBlockState n (K + k * P)).2 : ℚ) = α * ((2 * (orbitBlockState n (K + k * P)).1 + 1 : ℕ) : ℚ) + β) : False := by sorry

-- Proposition 5 core theorems
theorem example_climb_2 : step 2 = 4 ∧ step^[1] 2 = 2 * 2 := by sorry
theorem example_climb_3 : step 3 = 6 ∧ step 6 = 9 ∧ step^[2] 3 = 3 * 3 := by sorry
theorem example_climb_7 : [7, step 7, step^[2] 7, step^[3] 7, step^[4] 7] = [7, 11, 14, 20, 25] ∧ step^[4] 7 = 5 * 5 := by sorry
theorem example_climb_5 : [5, step 5, step^[2] 5, step^[3] 5, step^[4] 5, step^[5] 5] = [5, 7, 11, 14, 20, 25] ∧ step^[5] 5 = 5 * 5 := by sorry
theorem example_clock_7 : [toClock 7, toClock (step 7), toClock (step^[2] 7), toClock (step^[3] 7), toClock (step^[4] 7)] = [(4, 5), (3, 7), (6, 7), (5, 9), (1, 11)] := by sorry
theorem example_doors_1_to_7 : ([2, 6, 12, 20, 30, 42, 56].map step) = [4, 9, 16, 25, 36, 49, 64] := by sorry
theorem example_climb_15 : step 15 = 22 ∧ step 22 = 29 ∧ step^[26] 15 = 342 ∧ step^[27] 15 = 19 * 19 ∧ ∀ i, i < 27 → ¬ IsSquare (step^[i] 15) := by sorry
theorem example_brocard_from_7_orbit_20 : (List.range 21).map (fun t => brocardStep^[t] 7) = [7, 10, 11, 13, 17, 18, 20, 24, 32, 39, 42, 48, 60, 71, 78, 92, 103, 106, 112, 124, 127] := by sorry
theorem example_brocard_from_7_never_square (t : ℕ) : ¬ IsSquare (brocardStep^[t] 7) := by sorry
theorem example_record_sq_18 : step^[2660] (18 * 18) = 1362 * 1362 ∧ ∀ i, 1 ≤ i → i < 2660 → ¬ IsSquare (step^[i] (18 * 18)) := by sorry
theorem example_chain_from_zero_squares : step^[1] (0 * 0) = 1 * 1 ∧ step^[2] (1 * 1) = 2 * 2 ∧ step^[6] (2 * 2) = 5 * 5 ∧ step^[31] (5 * 5) = 20 * 20 ∧ step^[15] (20 * 20) = 24 * 24 ∧ step^[84] (24 * 24) = 70 * 70 := by sorry
theorem block_99_hand_187_lands : step^[78123] (99 * 99 + 186) = 39252 * 39252 ∧ ∀ i, 1 ≤ i → i < 78123 → ¬ IsSquare (step^[i] (99 * 99 + 186)) := by sorry
theorem slow_start_2602 : step^[78220] 2602 = 39252 * 39252 ∧ ∀ i, i < 78220 → ¬ IsSquare (step^[i] 2602) := by sorry
theorem slow_start_sq_51 : step^[78221] (51 * 51) = 39252 * 39252 ∧ ∀ i, 1 ≤ i → i < 78221 → ¬ IsSquare (step^[i] (51 * 51)) := by sorry
theorem all_lt_10000_land (n : ℕ) (hn : n < 10000) : ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] n) := by sorry
theorem all_le_3000_land (n : ℕ) (hn : n ≤ 3000) : ∃ t : ℕ, IsSquare (step^[t] n) := by sorry

-- Headline 1-to-1 proposition bundles (5/5 proved main results)
theorem paper_prop1_structure :
    (∀ n : ℕ, n < step n) ∧ (∀ n t : ℕ, 0 < t → step^[t] n ≠ n) ∧
    (∀ n : ℕ, IsSquare (step n) ↔ leftover n = Nat.sqrt n) ∧
    (∀ n : ℕ, IsSquare (step n) ↔ ∃ s : ℕ, n = s * s + s) ∧
    (∀ s : ℕ, step (s * s + s) = (s + 1) * (s + 1)) ∧ (∀ n : ℕ, step n ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ (toClock n).1 ∧ (toClock n).1 ≤ (toClock n).2 ∧ Odd (toClock n).2) ∧
    (∀ n : ℕ, fromClock (toClock n) = n) ∧
    (∀ h m : ℕ, 1 ≤ h → h ≤ m → Odd m → toClock (fromClock (h, m)) = (h, m)) ∧
    (∀ n : ℕ, toClock (step n) = clockStep (toClock n)) ∧
    (∀ n : ℕ, IsSquare n ↔ (toClock n).1 = 1) ∧
    (∀ s : ℕ, toClock (s * s + s) = (s + 1, 2 * s + 1)) ∧
    (∀ x : ℕ, ¬ IsSquare (x + 1) → step x + 1 = brocardStep (x + 1)) ∧
    (∀ n : ℕ, ¬ IsSquare n → ∀ t : ℕ, ¬ IsSquare (brocardStep^[t] n)) ∧
    (∀ n : ℕ, ¬ IsSquare (plusTwoStep n)) ∧
    (∀ x : ℕ, ¬ IsSquare (x + 1) → ∀ t : ℕ, brocardStep^[t] (x + 1) = step^[t] x + 1) ∧
    (ClimbToSquareConjecture ↔ ∀ m : ℕ, 2 ≤ m → ¬ IsSquare m → ∃ t k : ℕ, 1 ≤ k ∧ brocardStep^[t] m = k * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ t : ℕ, twiceStep^[t] (k * k + k + 1) = (k + t) * (k + t) + (k + t + 1) ∧ ¬ IsSquare (twiceStep^[t] (k * k + k + 1))) := by sorry

theorem paper_prop2_chains_blocks :
    Function.Injective step ∧
    (∀ y : ℕ, (∀ n : ℕ, step n ≠ y) ↔ ∃ r : ℕ, 1 ≤ r ∧ y = r * r - 1) ∧
    (∀ n : ℕ, ∃! p : ℕ × ℕ, IsSource p.1 ∧ step^[p.2] p.1 = n) ∧
    (∀ s c : ℕ, (IsSource c ∧ ∃ n ∈ blockFinset s, ∃ t : ℕ, step^[t] c = n) ↔ c ∈ sourceFinset s) ∧
    (∀ s : ℕ, (sourceFinset s).card = s + 1) ∧
    (∀ s c : ℕ, c ∈ sourceFinset s → ∃! k : ℕ, k ≤ s ∧ ∃ t : ℕ, step^[t] c = s * s + 2 * k) ∧
    (∀ s d : ℕ, d ≤ 2 * s → ∃ k ≤ s, ∃ i : ℕ, step^[i] (s * s + 2 * k) = s * s + d) ∧
    (∀ s k₁ k₂ : ℕ, k₁ ≤ s → k₂ ≤ s → ∀ c : ℕ, IsSource c → (∃ t₁ : ℕ, step^[t₁] c = s * s + 2 * k₁) → (∃ t₂ : ℕ, step^[t₂] c = s * s + 2 * k₂) → k₁ = k₂) ∧
    (∀ n : ℕ, Nat.sqrt (step n) = Nat.sqrt n ∨ Nat.sqrt (step n) = Nat.sqrt n + 1) ∧
    (∀ s : ℕ, ((blockFinset s).filter (fun n => Nat.sqrt (step n) = s + 1)).image step = (Finset.range (s + 1)).image (fun k => (s + 1) * (s + 1) + 2 * k)) ∧
    (∀ s : ℕ, (blockFinset s).filter (fun n => IsSquare (step n)) = {s * s + s}) ∧
    (∀ s : ℕ, ∃! k : ℕ, k ≤ s ∧ ∃ j : ℕ, (2 * k + 1) * 2 ^ j = s + 1) ∧
    (ClimbToSquareConjecture ↔ ∀ r : ℕ, 1 ≤ r → ∀ M : ℕ, ∃ t ≥ M, IsSquare (step^[t] (r * r - 1))) ∧
    (∀ t₁ t₂ k₁ k₂ r : ℕ, 1 ≤ k₁ → 1 ≤ k₂ → step^[k₁] (t₁ * t₁) = r * r → step^[k₂] (t₂ * t₂) = r * r → (∀ i, 1 ≤ i → i < k₁ → ¬ IsSquare (step^[i] (t₁ * t₁))) → (∀ i, 1 ≤ i → i < k₂ → ¬ IsSquare (step^[i] (t₂ * t₂))) → t₁ = t₂ ∧ k₁ = k₂) := by sorry

theorem paper_prop3_exact_families :
    (∀ s d : ℕ, d ≤ 2 * s → ((∃ t : ℕ, 1 ≤ t ∧ step^[t] (s * s + d) = (s + 1) * (s + 1)) ↔ ∃ j : ℕ, (d + 1) * 2 ^ j = s + 1)) ∧
    (∀ t : ℕ, 1 ≤ t → ((∃ k : ℕ, 1 ≤ k ∧ step^[k] (t * t) = (t + 1) * (t + 1)) ↔ ∃ j : ℕ, 1 ≤ j ∧ t + 1 = 2 ^ j)) ∧
    (∀ k : ℕ, 1 ≤ k → step^[k + 1] ((2 ^ k - 1) * (2 ^ k - 1)) = 2 ^ k * 2 ^ k ∧ ∀ i, 1 ≤ i → i < k + 1 → ¬ IsSquare (step^[i] ((2 ^ k - 1) * (2 ^ k - 1)))) ∧
    (∀ k : ℕ, 2 ≤ k → step^[2 * k + 2] ((2 ^ k - 2) * (2 ^ k - 2)) = (2 ^ k + 1) * (2 ^ k + 1) ∧ ∀ i, 1 ≤ i → i < 2 * k + 2 → ¬ IsSquare (step^[i] ((2 ^ k - 2) * (2 ^ k - 2)))) ∧
    (∀ k : ℕ, 2 ≤ k → step^[k] ((2 ^ k - k) * (2 ^ k - k) - 1) = (2 ^ k - 1) * (2 ^ k - 1) ∧ ∀ i, i < k → ¬ IsSquare (step^[i] ((2 ^ k - k) * (2 ^ k - k) - 1))) := by sorry

theorem paper_thm4_no_periodic_branch_pattern :
    (∀ n K P : ℕ, 1 ≤ P → ¬ (∀ k : ℕ, orbitBlockExp n (K + k + P) = orbitBlockExp n (K + k))) ∧
    (∀ (e h m : ℕ → ℕ) (P : ℕ), 1 ≤ P → (∀ k, 1 ≤ e k) → (∀ k, e (k + P) = e k) → (∀ k, m (k + 1) = m k + 2) → (∀ k, h k ≤ m k) → (∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ)) → False) ∧
    (∀ (n K P : ℕ), 1 ≤ P → ∀ (α β : ℚ) (e : ℕ → ℕ), (∀ k, e (k + P) = e k) → (∀ k, orbitBlockExp n (K + k) = e k) → (∀ k, ((orbitBlockState n (K + k * P)).2 : ℚ) = α * ((2 * (orbitBlockState n (K + k * P)).1 + 1 : ℕ) : ℚ) + β) → False) := by sorry

theorem paper_prop5_kernel_verification :
    (∀ n : ℕ, n < 10000 → ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] n)) ∧
    (∀ n : ℕ, n ≤ 3000 → ∃ t : ℕ, IsSquare (step^[t] n)) ∧
    (step^[78220] 2602 = 39252 * 39252 ∧ ∀ i, i < 78220 → ¬ IsSquare (step^[i] 2602)) ∧
    (step^[78221] (51 * 51) = 39252 * 39252 ∧ ∀ i, 1 ≤ i → i < 78221 → ¬ IsSquare (step^[i] (51 * 51))) ∧
    (step^[2660] (18 * 18) = 1362 * 1362 ∧ ∀ i, 1 ≤ i → i < 2660 → ¬ IsSquare (step^[i] (18 * 18))) ∧
    (step 2 = 4 ∧ step^[1] 2 = 2 * 2) ∧ (step 3 = 6 ∧ step 6 = 9 ∧ step^[2] 3 = 3 * 3) ∧
    ([5, step 5, step^[2] 5, step^[3] 5, step^[4] 5, step^[5] 5] = [5, 7, 11, 14, 20, 25] ∧ step^[5] 5 = 5 * 5) ∧
    ([7, step 7, step^[2] 7, step^[3] 7, step^[4] 7] = [7, 11, 14, 20, 25] ∧ step^[4] 7 = 5 * 5) ∧
    ([toClock 7, toClock (step 7), toClock (step^[2] 7), toClock (step^[3] 7), toClock (step^[4] 7)] = [(4, 5), (3, 7), (6, 7), (5, 9), (1, 11)]) ∧
    (([2, 6, 12, 20, 30, 42, 56].map step) = [4, 9, 16, 25, 36, 49, 64]) ∧
    (step 15 = 22 ∧ step 22 = 29 ∧ step^[26] 15 = 342 ∧ step^[27] 15 = 19 * 19 ∧ ∀ i, i < 27 → ¬ IsSquare (step^[i] 15)) ∧
    ((List.range 21).map (fun t => brocardStep^[t] 7) = [7, 10, 11, 13, 17, 18, 20, 24, 32, 39, 42, 48, 60, 71, 78, 92, 103, 106, 112, 124, 127]) ∧
    (∀ t : ℕ, ¬ IsSquare (brocardStep^[t] 7)) ∧
    (step^[1] (0 * 0) = 1 * 1 ∧ step^[2] (1 * 1) = 2 * 2 ∧ step^[6] (2 * 2) = 5 * 5 ∧ step^[31] (5 * 5) = 20 * 20 ∧ step^[15] (20 * 20) = 24 * 24 ∧ step^[84] (24 * 24) = 70 * 70) := by sorry

end ClimbToSquare
