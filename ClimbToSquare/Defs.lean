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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Strict Growth, Unique Door, and Clock Form for `ClimbToSquare`

Formalizes the definitions, open conjecture statement, and foundational structural theorems for
*The climb to a square* (`climb-to-a-square`):

1. Faithful definitions: `leftover`, `step` (`T(n) = n + d + 1`), `brocardStep` (`W(n) = n + d`),
   `plusTwoStep` (`n + d + 2`), `twiceStep` (`n + 2d`), `IsSquare`, and the open conjecture
   `ClimbToSquareConjecture` (stated faithfully, not claimed proved).
2. Strict growth `n < step n`, step-size bounds `1 ≤ step n - n ≤ 2 * Nat.sqrt n + 1`, strict
   monotonicity of orbits, and absence of cycles of any positive length.
3. Exact block transition formulas for `n = s^2 + d` (`0 ≤ d ≤ 2s`) in the stay (`d < s`) and
   advance (`d ≥ s`) regimes, plus `Nat.sqrt (step n) ∈ {Nat.sqrt n, Nat.sqrt n + 1}`.
4. The unique door onto a square: `IsSquare (step n) ↔ ∃ s, n = s * s + s` (and for `n ≥ 1`,
   `∃ s ≥ 1, n = s * s + s`), stepping `s^2 + s ↦ (s + 1)^2`.
5. Exact equivalence with the growing clock form `toClock` / `clockStep` (`h = d + 1`,
   `m = 2s + 1`, doubling or wrapping `2h - m` with `m ↦ m + 2`).
-/

@[expose] public section

namespace ClimbToSquare

/-! ## Section 1: Core Definitions and the Open Conjecture -/

/-- The leftover (square excess) of `n` above the largest square not exceeding `n`:
`d = n - ⌊√n⌋²`. -/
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

/-- **Open Conjecture (`climb-to-a-square`):** from every natural number `n`, repeating
`step` eventually reaches a perfect square. Stated faithfully; NOT claimed proved. -/
def ClimbToSquareConjecture : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsSquare (step^[t] n)

/-- Positive-start formulation of the open conjecture (`n ≥ 1`). -/
def ClimbToSquareConjecturePos : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, IsSquare (step^[t] n)

/-- Strict positive-time formulation: every `n` reaches a perfect square after at least one step. -/
def ClimbToSquareConjectureStrict : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] n)

theorem step_def (n : ℕ) : step n = n + (n - Nat.sqrt n * Nat.sqrt n) + 1 := rfl
theorem brocardStep_def (n : ℕ) : brocardStep n = n + (n - Nat.sqrt n * Nat.sqrt n) := rfl
theorem plusTwoStep_def (n : ℕ) : plusTwoStep n = n + (n - Nat.sqrt n * Nat.sqrt n) + 2 := rfl
theorem twiceStep_def (n : ℕ) : twiceStep n = n + 2 * (n - Nat.sqrt n * Nat.sqrt n) := rfl

/-! ## Section 2: Square and Block Decomposition -/

theorem sqrt_eq_iff (n s : ℕ) :
    Nat.sqrt n = s ↔ s * s ≤ n ∧ n < (s + 1) * (s + 1) := by
  constructor
  · rintro rfl
    exact ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩
  · rintro ⟨h1, h2⟩
    have hlo : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
    have hhi : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hlt1 : Nat.sqrt n < s + 1 := by nlinarith
    have hlt2 : s < Nat.sqrt n + 1 := by nlinarith
    omega

theorem sqrt_sq_add_of_le (s d : ℕ) (hd : d ≤ 2 * s) :
    Nat.sqrt (s * s + d) = s := by
  rw [sqrt_eq_iff]
  constructor
  · omega
  · have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    omega

theorem leftover_le_two_mul_sqrt (n : ℕ) :
    leftover n ≤ 2 * Nat.sqrt n := by
  unfold leftover
  have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have h3 : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) = Nat.sqrt n * Nat.sqrt n + 2 * Nat.sqrt n + 1 := by
    ring
  omega

theorem sq_add_leftover (n : ℕ) :
    Nat.sqrt n * Nat.sqrt n + leftover n = n := by
  unfold leftover
  exact Nat.add_sub_of_le (Nat.sqrt_le n)

theorem leftover_sq_add_of_le (s d : ℕ) (hd : d ≤ 2 * s) :
    leftover (s * s + d) = d := by
  unfold leftover
  rw [sqrt_sq_add_of_le s d hd]
  omega

theorem isSquare_iff_sqrt_mul_sqrt (n : ℕ) :
    IsSquare n ↔ Nat.sqrt n * Nat.sqrt n = n := by
  constructor
  · rintro ⟨r, rfl⟩
    rw [Nat.sqrt_eq]
  · intro h
    exact ⟨Nat.sqrt n, h⟩

-- Same term as Challenge.lean, so the Comparator sees equal values and aux names.
instance decidableIsSquare : DecidablePred IsSquare :=
  fun n => decidable_of_iff (Nat.sqrt n * Nat.sqrt n = n)
    ⟨fun h => ⟨Nat.sqrt n, h⟩, fun ⟨r, hr⟩ => hr ▸ (Nat.sqrt_eq r).symm ▸ rfl⟩

theorem leftover_eq_zero_iff_isSquare (n : ℕ) :
    leftover n = 0 ↔ IsSquare n := by
  rw [isSquare_iff_sqrt_mul_sqrt]
  unfold leftover
  have h : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  omega

theorem isSquare_sq_add_iff (s d : ℕ) (hd : d ≤ 2 * s) :
    IsSquare (s * s + d) ↔ d = 0 := by
  rw [← leftover_eq_zero_iff_isSquare, leftover_sq_add_of_le s d hd]

theorem step_eq_add_leftover_add_one (n : ℕ) :
    step n = n + leftover n + 1 := rfl

theorem step_eq_two_mul_sub_sq_add_one (n : ℕ) :
    step n = 2 * n - Nat.sqrt n ^ 2 + 1 := by
  rw [step_def, sq]
  have h : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  omega

theorem step_eq_two_mul_add_one_sub_sq (n : ℕ) :
    step n = 2 * n + 1 - Nat.sqrt n ^ 2 := by
  rw [step_def, sq]
  have h : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  omega

/-! ## Section 3: Strict Growth and Absence of Cycles -/

theorem lt_step (n : ℕ) : n < step n := by
  rw [step_def]
  omega

theorem step_pos (n : ℕ) : 1 ≤ step n := by
  rw [step_def]
  omega

theorem step_sub_bounds (n : ℕ) :
    1 ≤ step n - n ∧ step n - n ≤ 2 * Nat.sqrt n + 1 := by
  have h := leftover_le_two_mul_sqrt n
  rw [step_eq_add_leftover_add_one]
  omega

theorem step_iterate_strictMono (n : ℕ) :
    StrictMono (fun t => step^[t] n) := by
  refine strictMono_nat_of_lt_succ (fun t => ?_)
  rw [Function.iterate_succ_apply']
  exact lt_step _

theorem le_step_iterate (n t : ℕ) : n + t ≤ step^[t] n := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hlt := lt_step (step^[k] n)
    omega

/-- The climb has no cycles of any positive length. -/
theorem no_cycles (n : ℕ) {t : ℕ} (ht : 0 < t) : step^[t] n ≠ n := by
  have h := step_iterate_strictMono n ht
  simpa using h.ne'

/-! ## Section 4: Block Transition Formulas -/

/-- Stay-in-block transition (`d < s`): `s² + d ↦ s² + (2d + 1)`. -/
theorem step_of_lt (s d : ℕ) (hd : d < s) :
    step (s * s + d) = s * s + (2 * d + 1) := by
  rw [step_def, sqrt_sq_add_of_le s d (by omega)]
  omega

theorem sqrt_step_of_lt (s d : ℕ) (hd : d < s) :
    Nat.sqrt (step (s * s + d)) = s := by
  rw [step_of_lt s d hd]
  exact sqrt_sq_add_of_le s (2 * d + 1) (by omega)

theorem leftover_step_of_lt (s d : ℕ) (hd : d < s) :
    leftover (step (s * s + d)) = 2 * d + 1 := by
  rw [step_of_lt s d hd]
  exact leftover_sq_add_of_le s (2 * d + 1) (by omega)

theorem not_isSquare_step_of_lt (s d : ℕ) (hd : d < s) :
    ¬ IsSquare (step (s * s + d)) := by
  rw [← leftover_eq_zero_iff_isSquare, leftover_step_of_lt s d hd]
  omega

/-- Advance-block transition (`s ≤ d ≤ 2s`): `s² + d ↦ (s + 1)² + (2d - 2s)`. -/
theorem step_of_ge (s d : ℕ) (h1 : s ≤ d) (h2 : d ≤ 2 * s) :
    step (s * s + d) = (s + 1) * (s + 1) + (2 * d - 2 * s) := by
  rw [step_def, sqrt_sq_add_of_le s d h2]
  have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  omega

theorem sqrt_step_of_ge (s d : ℕ) (h1 : s ≤ d) (h2 : d ≤ 2 * s) :
    Nat.sqrt (step (s * s + d)) = s + 1 := by
  rw [step_of_ge s d h1 h2]
  exact sqrt_sq_add_of_le (s + 1) (2 * d - 2 * s) (by omega)

theorem leftover_step_of_ge (s d : ℕ) (h1 : s ≤ d) (h2 : d ≤ 2 * s) :
    leftover (step (s * s + d)) = 2 * d - 2 * s := by
  rw [step_of_ge s d h1 h2]
  exact leftover_sq_add_of_le (s + 1) (2 * d - 2 * s) (by omega)

/-- Every step either stays in the same block `s` or advances by exactly one block to `s + 1`. -/
theorem sqrt_step_eq_or_succ (n : ℕ) :
    Nat.sqrt (step n) = Nat.sqrt n ∨ Nat.sqrt (step n) = Nat.sqrt n + 1 := by
  set s := Nat.sqrt n
  set d := leftover n
  have hn : n = s * s + d := (sq_add_leftover n).symm
  have hd : d ≤ 2 * s := leftover_le_two_mul_sqrt n
  rw [hn]
  by_cases hlt : d < s
  · left; exact sqrt_step_of_lt s d hlt
  · right; exact sqrt_step_of_ge s d (by omega) hd

theorem sqrt_le_sqrt_step (n : ℕ) : Nat.sqrt n ≤ Nat.sqrt (step n) := by
  rcases sqrt_step_eq_or_succ n with h | h <;> omega

theorem sqrt_step_le_succ (n : ℕ) : Nat.sqrt (step n) ≤ Nat.sqrt n + 1 := by
  rcases sqrt_step_eq_or_succ n with h | h <;> omega

/-! ## Section 5: The Unique Door onto a Square -/

/-- Every door `s² + s = s(s + 1)` steps directly onto `(s + 1)²`. -/
theorem step_door (s : ℕ) : step (s * s + s) = (s + 1) * (s + 1) := by
  have h := step_of_ge s s (le_refl s) (by omega)
  simpa using h

/-- A step lands on a square if and only if the leftover equals the square root (`d = s`). -/
theorem isSquare_step_iff_leftover_eq_sqrt (n : ℕ) :
    IsSquare (step n) ↔ leftover n = Nat.sqrt n := by
  set s := Nat.sqrt n
  set d := leftover n
  have hn : n = s * s + d := (sq_add_leftover n).symm
  have hd : d ≤ 2 * s := leftover_le_two_mul_sqrt n
  rw [hn]
  by_cases hlt : d < s
  · constructor
    · intro hsq
      exact False.elim (not_isSquare_step_of_lt s d hlt hsq)
    · intro h
      omega
  · rw [← leftover_eq_zero_iff_isSquare, leftover_step_of_ge s d (by omega) hd]
    omega

/-- **The Unique Door Theorem (all `n : ℕ`):** `step n` is a perfect square if and only if
`n = s² + s` for some `s : ℕ` (including `n = 0` with `s = 0`, stepping `0 ↦ 1`). -/
theorem isSquare_step_iff (n : ℕ) :
    IsSquare (step n) ↔ ∃ s : ℕ, n = s * s + s := by
  rw [isSquare_step_iff_leftover_eq_sqrt]
  constructor
  · intro h
    refine ⟨Nat.sqrt n, ?_⟩
    have hsq := sq_add_leftover n
    omega
  · rintro ⟨s, rfl⟩
    rw [sqrt_sq_add_of_le s s (by omega), leftover_sq_add_of_le s s (by omega)]

/-- **The Unique Door Theorem (`n ≥ 1`):** for `n ≥ 1`, `step n` is a perfect square if and only
if `n = s² + s` for some `s ≥ 1`. -/
theorem isSquare_step_iff_pos {n : ℕ} (hn : 1 ≤ n) :
    IsSquare (step n) ↔ ∃ s : ℕ, 1 ≤ s ∧ n = s * s + s := by
  rw [isSquare_step_iff]
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨s, ?_, rfl⟩
    by_contra hs
    have : s = 0 := by omega
    subst this
    omega
  · rintro ⟨s, _, rfl⟩
    exact ⟨s, rfl⟩

/-- Exact characterization of preimages of squares: `step n = k²` iff `k ≥ 1` and
`n = (k - 1)² + (k - 1)`. -/
theorem step_eq_sq_iff (n k : ℕ) :
    step n = k * k ↔ 1 ≤ k ∧ n = (k - 1) * (k - 1) + (k - 1) := by
  constructor
  · intro h
    have hpos : 1 ≤ k := by
      have hs := step_pos n
      by_contra hk
      have : k = 0 := by omega
      subst this
      omega
    have hsq : IsSquare (step n) := ⟨k, h.symm⟩
    rcases (isSquare_step_iff n).mp hsq with ⟨s, rfl⟩
    rw [step_door] at h
    have hs : s + 1 = k := by nlinarith
    refine ⟨hpos, ?_⟩
    have : s = k - 1 := by omega
    rw [this]
  · rintro ⟨hk, rfl⟩
    have := step_door (k - 1)
    have hk' : k - 1 + 1 = k := by omega
    rw [hk'] at this
    exact this

/-! ## Section 6: Exact Equivalence with the Growing Clock Form -/

/-- Clock reading `(h, m)` of `n = s² + d`: hand `h = d + 1` on a clock of `m = 2s + 1` hours. -/
def toClock (n : ℕ) : ℕ × ℕ :=
  (leftover n + 1, 2 * Nat.sqrt n + 1)

/-- One step of the growing clock: double the hand if `2h ≤ m`, otherwise wrap to `2h - m` and
add two hours (`m ↦ m + 2`). -/
def clockStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if 2 * p.1 ≤ p.2 then (2 * p.1, p.2) else (2 * p.1 - p.2, p.2 + 2)

/-- Inverse of `toClock` on valid clock states `(h, m)` with `Odd m` and `1 ≤ h ≤ m`. -/
def fromClock (p : ℕ × ℕ) : ℕ :=
  let s := (p.2 - 1) / 2
  s * s + (p.1 - 1)

theorem toClock_valid (n : ℕ) :
    1 ≤ (toClock n).1 ∧ (toClock n).1 ≤ (toClock n).2 ∧ Odd (toClock n).2 := by
  unfold toClock
  have h := leftover_le_two_mul_sqrt n
  refine ⟨by omega, by omega, ⟨Nat.sqrt n, by omega⟩⟩

theorem fromClock_toClock (n : ℕ) : fromClock (toClock n) = n := by
  unfold fromClock toClock
  dsimp only
  have h := sq_add_leftover n
  have hdiv : (2 * Nat.sqrt n + 1 - 1) / 2 = Nat.sqrt n := by omega
  rw [hdiv, Nat.add_sub_cancel]
  exact h

theorem toClock_fromClock {h m : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ m) (hm : Odd m) :
    toClock (fromClock (h, m)) = (h, m) := by
  rcases hm with ⟨s, rfl⟩
  unfold fromClock toClock
  dsimp only
  have hdiv : (2 * s + 1 - 1) / 2 = s := by omega
  rw [hdiv]
  have hd : h - 1 ≤ 2 * s := by omega
  rw [sqrt_sq_add_of_le s (h - 1) hd, leftover_sq_add_of_le s (h - 1) hd]
  exact Prod.ext (by omega) rfl

/-- **The Clock Form Theorem:** for every `n : ℕ`, `step` conjugates exactly to `clockStep`. -/
theorem toClock_step (n : ℕ) : toClock (step n) = clockStep (toClock n) := by
  set s := Nat.sqrt n
  set d := leftover n
  have hn : n = s * s + d := (sq_add_leftover n).symm
  have hd : d ≤ 2 * s := leftover_le_two_mul_sqrt n
  have htc : toClock n = (d + 1, 2 * s + 1) := rfl
  rw [htc]
  unfold clockStep
  dsimp only
  by_cases hlt : d < s
  · have hc : 2 * (d + 1) ≤ 2 * s + 1 := by omega
    simp only [hc, ↓reduceIte]
    unfold toClock
    rw [hn, sqrt_step_of_lt s d hlt, leftover_step_of_lt s d hlt]
    exact Prod.ext (by omega) rfl
  · have hc : ¬ 2 * (d + 1) ≤ 2 * s + 1 := by omega
    simp only [hc, ↓reduceIte]
    unfold toClock
    rw [hn, sqrt_step_of_ge s d (by omega) hd, leftover_step_of_ge s d (by omega) hd]
    exact Prod.ext (by omega) (by omega)

/-- Iterated clock conjugacy: `toClock (step^[t] n) = clockStep^[t] (toClock n)`. -/
theorem toClock_iterate (n t : ℕ) :
    toClock (step^[t] n) = clockStep^[t] (toClock n) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', toClock_step, ih]

/-- `n` is a square if and only if its clock hand sits at hour `1`. -/
theorem isSquare_iff_clock_hand_one (n : ℕ) :
    IsSquare n ↔ (toClock n).1 = 1 := by
  unfold toClock
  rw [← leftover_eq_zero_iff_isSquare]
  dsimp only
  omega

/-! ## Section 7: Equivalence of Conjecture Formulations -/

theorem conjecture_iff_pos :
    ClimbToSquareConjecture ↔ ClimbToSquareConjecturePos := by
  constructor
  · intro h n _
    exact h n
  · intro h n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, ⟨0, rfl⟩⟩
    · exact h n hn

theorem conjecture_iff_strict :
    ClimbToSquareConjecture ↔ ClimbToSquareConjectureStrict := by
  constructor
  · intro h n
    rcases h (step n) with ⟨t, ht⟩
    refine ⟨t + 1, by omega, ?_⟩
    rwa [Function.iterate_succ_apply]
  · intro h n
    rcases h n with ⟨t, _, ht⟩
    exact ⟨t, ht⟩

/-- The conjecture holds if and only if every orbit hits infinitely many squares. -/
theorem conjecture_iff_infinitely_many_squares :
    ClimbToSquareConjecture ↔ ∀ n M : ℕ, ∃ t ≥ M, IsSquare (step^[t] n) := by
  constructor
  · intro h n M
    rcases h (step^[M] n) with ⟨k, hk⟩
    refine ⟨k + M, by omega, ?_⟩
    rwa [Function.iterate_add_apply]
  · intro h n
    rcases h n 0 with ⟨t, _, ht⟩
    exact ⟨t, ht⟩

end ClimbToSquare
