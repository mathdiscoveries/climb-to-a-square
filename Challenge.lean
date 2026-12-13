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

/-!
# Statement-First Palomar Challenge Surface for `ClimbToSquare`

Standalone definitions, one proved well-definedness helper (`blockWrapExp_exists`),
and 29 headline theorem statements matching `ClimbToSquare` across all five proved
main results (Propositions 1–3, Theorem 4, and Proposition 5). The 29 `sorry`
placeholders are intentional per the Palomar Comparator interface and are proved
unconditionally in `Solution.lean` / `ClimbToSquare/*.lean`.
-/

@[expose] public section

namespace ClimbToSquare

/-- The square excess (leftover) `d = n - ⌊√n⌋²` of `n` above the largest square `≤ n`. -/
def leftover (n : ℕ) : ℕ :=
  n - Nat.sqrt n * Nat.sqrt n

/-- One step of the climb (`T`): write `n = s² + d` with `s = ⌊√n⌋` and send `n ↦ n + d + 1`. -/
def step (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + (n - s * s) + 1

/-- One step of Brocard's walk (`W`, OEIS A094761): `n ↦ n + d` without the `+1`. -/
def brocardStep (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + (n - s * s)

/-- The `+2` variant: `n ↦ n + d + 2`. -/
def plusTwoStep (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + (n - s * s) + 2

/-- The `n + 2d` rule (OEIS A094765 / A094766), used as the contrast with eternal trajectories. -/
def twiceStep (n : ℕ) : ℕ :=
  let s := Nat.sqrt n
  n + 2 * (n - s * s)

/-- Predicate expressing that `n` is a perfect square. -/
def IsSquare (n : ℕ) : Prop :=
  ∃ r : ℕ, r * r = n

/-- Open Conjecture (`climb-to-a-square`, Conjecture 6): from every `n : ℕ`, repeating `step`
eventually reaches a perfect square. Stated faithfully; remains open and is not claimed proved. -/
def ClimbToSquareConjecture : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsSquare (step^[t] n)

instance decidableIsSquare : DecidablePred IsSquare :=
  fun n => decidable_of_iff (Nat.sqrt n * Nat.sqrt n = n)
    ⟨fun h => ⟨Nat.sqrt n, h⟩, fun ⟨r, hr⟩ => hr ▸ (Nat.sqrt_eq r).symm ▸ rfl⟩

/-- Clock reading `(h, m)` of `n = s² + d`: hand `h = d + 1` on a clock of `m = 2s + 1` hours. -/
def toClock (n : ℕ) : ℕ × ℕ :=
  (leftover n + 1, 2 * Nat.sqrt n + 1)

/-- One step of the growing clock: double `h` if `2h ≤ m`, else wrap to `2h - m` and raise `m` by `2`. -/
def clockStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if 2 * p.1 ≤ p.2 then (2 * p.1, p.2) else (2 * p.1 - p.2, p.2 + 2)

/-- Block `s`: the `2s + 1` numbers `[s², (s + 1)²)` with square root `s`. -/
def blockFinset (s : ℕ) : Finset ℕ :=
  Finset.Ico (s * s) ((s + 1) * (s + 1))

/-- The `s + 1` chain sources born in blocks `0..s`: `r² - 1` for `1 ≤ r ≤ s + 1`. -/
def sourceFinset (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (s + 1)).image (fun r => r * r - 1)

/-- Helper existence lemma guaranteeing well-definedness of `Nat.find` in `blockWrapExp`. -/
theorem blockWrapExp_exists (s h : ℕ) : ∃ j : ℕ, s + 1 ≤ max 1 h * 2 ^ j :=
  ⟨s + 1, Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_mul_of_pos_left (2 ^ (s + 1)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 h)))⟩

/-- Unique wrap exponent `j` satisfying `s + 1 ≤ max 1 h * 2^j` (minimal such `j`). -/
noncomputable def blockWrapExp (s h : ℕ) : ℕ :=
  @Nat.find (fun j => s + 1 ≤ max 1 h * 2 ^ j) (Classical.decPred _) (blockWrapExp_exists s h)

/-- One block-jump transition `(s, h) ↦ (s + 1, h * 2^(j + 1) - (2s + 1))`. -/
noncomputable def blockJumpState (p : ℕ × ℕ) : ℕ × ℕ :=
  let j := blockWrapExp p.1 p.2
  (p.1 + 1, p.2 * 2 ^ (j + 1) - (2 * p.1 + 1))

/-- The `k`-th block state `(s_k, h_k)` along the `step`-orbit of `n`. -/
noncomputable def orbitBlockState (n k : ℕ) : ℕ × ℕ :=
  blockJumpState^[k] (Nat.sqrt n, leftover n + 1)

/-- Number of `step` applications spent crossing block `k` along `n`'s orbit (`≥ 1`). -/
noncomputable def orbitBlockExp (n k : ℕ) : ℕ :=
  let p := orbitBlockState n k
  blockWrapExp p.1 p.2 + 1

-- Proposition 1 (Monotonicity, unique door, clock form, Brocard shift, neighbouring maps)
theorem lt_step (n : ℕ) : n < step n := by sorry
theorem no_cycles (n : ℕ) {t : ℕ} (ht : 0 < t) : step^[t] n ≠ n := by sorry
theorem isSquare_step_iff (n : ℕ) : IsSquare (step n) ↔ ∃ s : ℕ, n = s * s + s := by sorry
theorem step_door (s : ℕ) : step (s * s + s) = (s + 1) * (s + 1) := by sorry
theorem toClock_step (n : ℕ) : toClock (step n) = clockStep (toClock n) := by sorry
theorem brocardStep_iterate_eq_step_add_one {x : ℕ} (hx : ¬ IsSquare (x + 1)) (t : ℕ) :
    brocardStep^[t] (x + 1) = step^[t] x + 1 := by sorry
theorem not_isSquare_brocardStep_iterate {n : ℕ} (hn : ¬ IsSquare n) (t : ℕ) :
    ¬ IsSquare (brocardStep^[t] n) := by sorry
theorem not_isSquare_plusTwoStep (n : ℕ) : ¬ IsSquare (plusTwoStep n) := by sorry
theorem conjecture_iff_brocard_hits_sq_add_one :
    ClimbToSquareConjecture ↔
      ∀ m : ℕ, 2 ≤ m → ¬ IsSquare m → ∃ t k : ℕ, brocardStep^[t] m = k * k + 1 := by sorry
theorem twiceStep_eternal_orbit (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    twiceStep^[t] (k * k + k + 1) = (k + t) * (k + t) + (k + t + 1) := by sorry
theorem twiceStep_eternal_never_square (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ¬ IsSquare (twiceStep^[t] (k * k + k + 1)) := by sorry

-- Proposition 2 (Injectivity, chain decomposition, block census, induced square map)
theorem step_injective : Function.Injective step := by sorry
theorem not_mem_range_step_iff (y : ℕ) :
    (∀ n : ℕ, step n ≠ y) ↔ ∃ r : ℕ, 1 ≤ r ∧ y = r * r - 1 := by sorry
theorem card_sourceFinset (s : ℕ) : (sourceFinset s).card = s + 1 := by sorry
theorem block_exit_conservation (s : ℕ) :
    ((blockFinset s).filter (fun n => Nat.sqrt (step n) = s + 1)).image step =
      (Finset.range (s + 1)).image (fun k => (s + 1) * (s + 1) + 2 * k) := by sorry
theorem blockFinset_filter_isSquare_step (s : ℕ) :
    (blockFinset s).filter (fun n => IsSquare (step n)) = {s * s + s} := by sorry
theorem conjecture_iff_every_chain_infinitely_many_squares :
    ClimbToSquareConjecture ↔
      ∀ r : ℕ, 1 ≤ r → ∀ M : ℕ, ∃ t ≥ M, IsSquare (step^[t] (r * r - 1)) := by sorry
theorem landing_sq_injective {t₁ t₂ k₁ k₂ r : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h1 : step^[k₁] (t₁ * t₁) = r * r)
    (h2 : step^[k₂] (t₂ * t₂) = r * r)
    (hmin₁ : ∀ i, 1 ≤ i → i < k₁ → ¬ IsSquare (step^[i] (t₁ * t₁)))
    (hmin₂ : ∀ i, 1 ≤ i → i < k₂ → ¬ IsSquare (step^[i] (t₂ * t₂))) :
    t₁ = t₂ ∧ k₁ = k₂ := by sorry

-- Proposition 3 (One-block landing criterion and explicit infinite families)
theorem one_block_law (s d : ℕ) (hd : d ≤ 2 * s) :
    (∃ t : ℕ, 1 ≤ t ∧ step^[t] (s * s + d) = (s + 1) * (s + 1)) ↔
      ∃ j : ℕ, (d + 1) * 2 ^ j = s + 1 := by sorry
theorem one_block_law_sq (t : ℕ) :
    (∃ k : ℕ, 1 ≤ k ∧ step^[k] (t * t) = (t + 1) * (t + 1)) ↔
      ∃ j : ℕ, t + 1 = 2 ^ j := by sorry
theorem family_mersenne (k : ℕ) (hk : 1 ≤ k) :
    step^[k + 1] ((2 ^ k - 1) * (2 ^ k - 1)) = 2 ^ k * 2 ^ k ∧
      ∀ i, 1 ≤ i → i < k + 1 → ¬ IsSquare (step^[i] ((2 ^ k - 1) * (2 ^ k - 1))) := by sorry
theorem family_pow2_sub_two (k : ℕ) (hk : 2 ≤ k) :
    step^[2 * k + 2] ((2 ^ k - 2) * (2 ^ k - 2)) = (2 ^ k + 1) * (2 ^ k + 1) ∧
      ∀ i, 1 ≤ i → i < 2 * k + 2 → ¬ IsSquare (step^[i] ((2 ^ k - 2) * (2 ^ k - 2))) := by sorry
theorem family_deficit_source (k : ℕ) (hk : 2 ≤ k) :
    step^[k] ((2 ^ k - k) * (2 ^ k - k) - 1) = (2 ^ k - 1) * (2 ^ k - 1) ∧
      ∀ i, i < k → ¬ IsSquare (step^[i] ((2 ^ k - k) * (2 ^ k - k) - 1)) := by sorry

-- Theorem 4 (Block-jump clock recurrence and non-existence of eventually periodic branch patterns)
theorem orbitBlockState_rec (n k : ℕ) :
    ((orbitBlockState n (k + 1)).2 : ℚ) =
      (2 : ℚ) ^ (orbitBlockExp n k) * ((orbitBlockState n k).2 : ℚ) -
        ((2 * (orbitBlockState n k).1 + 1 : ℕ) : ℚ) := by sorry
theorem no_eventually_periodic_block_pattern (n K P : ℕ) (hP : 1 ≤ P) :
    ¬ (∀ k : ℕ, orbitBlockExp n (K + k + P) = orbitBlockExp n (K + k)) := by sorry

-- Proposition 5 (Pure-kernel verification below 10,000 and slow-start witnesses)
theorem all_lt_10000_land (n : ℕ) (hn : n < 10000) :
    ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] n) := by sorry
theorem slow_start_2602 :
    step^[78220] 2602 = 39252 * 39252 ∧
      ∀ i, i < 78220 → ¬ IsSquare (step^[i] 2602) := by sorry
theorem slow_start_sq_51 :
    step^[78221] (51 * 51) = 39252 * 39252 ∧
      ∀ i, 1 ≤ i → i < 78221 → ¬ IsSquare (step^[i] (51 * 51)) := by sorry
theorem example_record_sq_18 :
    step^[2660] (18 * 18) = 1362 * 1362 ∧
      ∀ i, 1 ≤ i → i < 2660 → ¬ IsSquare (step^[i] (18 * 18)) := by sorry

end ClimbToSquare
