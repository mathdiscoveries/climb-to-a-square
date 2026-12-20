/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClimbToSquare.ExactFamilies
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# No Eventually Periodic Block-Pattern or Periodic Eternal Affine Family

Proves unconditionally for **all** period lengths `P ≥ 1` that no orbit of `step` can follow an
eventually periodic block-crossing step-count pattern (Theorem 4 of the companion paper):

1. **Multi-block affine composition (`blockCoeff`):** over any `L` consecutive blocks with
   doubling-and-wrap step counts `e(n), ..., e(n + L - 1)` (`e_k ≥ 1`), the clock hand obeys
   `h_{n + L} = 2^{E_L} h_n - A_L m_n - B_L`, with `L ≤ E_L` and `1 ≤ A_L ≤ 2^{E_L} - 1`.
2. **Exponential-divergence forcing (`periodic_orbit_eq_affine`):** any valid clock-jump orbit
   `(h_k, m_k)` (`1 ≤ h_k ≤ m_k`, `m_{k+1} = m_k + 2`) with a `P`-periodic exponent sequence `e`
   must coincide identically with the unique rational affine solution
   `h_k = α(k) m_k + β(k)` for every `k : ℕ`.
3. **All-ones classification (`affine_solution_forces_all_ones`):** for ANY period `P ≥ 1`, if
   the periodic rational affine solution `α(n) m_n + β(n)` is integer-valued at every block `n`,
   then `e` must be the all-ones pattern (`∀ n, e n = 1`), forcing `α(n) = 1` and `β(n) = 2`,
   i.e. `h_n = m_n + 2` — strictly outside the valid clock domain `[1, m_n]`.
4. **No periodic or eventually periodic block pattern (`no_periodic_clock_pattern`,
   `no_eventually_periodic_block_pattern`, `no_eternal_affine_family`):** no orbit of `step`
   from any starting number `n : ℕ` can ever follow an eventually periodic pattern of block
   transitions or a rational affine formula `h = α m + β` sampled once per period along an
   eventually periodic block-crossing pattern.
-/

@[expose] public section

namespace ClimbToSquare

/-! ## Section 1: Multi-Block Affine Composition -/

/-- Accumulated `(E, A, B)` coefficients over `L` blocks starting at index `n` under exponent
sequence `e : ℕ → ℕ`: `h_{n + L} = 2^E h_n - A m_n - B`. -/
def blockCoeff (e : ℕ → ℕ) (n : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 0, 0)
  | L + 1 =>
    let r := blockCoeff e n L
    let ek := e (n + L)
    (r.1 + ek, 2 ^ ek * r.2.1 + 1, 2 ^ ek * r.2.2 + 2 * L)

theorem blockCoeff_periodic {e : ℕ → ℕ} {P : ℕ} (hper : ∀ k, e (k + P) = e k)
    (n k L : ℕ) : blockCoeff e (n + k * P) L = blockCoeff e n L := by
  have hshift : ∀ t, e (t + k * P) = e t := by
    intro t
    induction k with
    | zero => simp
    | succ j ih =>
      have : t + (j + 1) * P = (t + j * P) + P := by ring
      rw [this, hper, ih]
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [blockCoeff, ih]
    have hidx : n + k * P + L = (n + L) + k * P := by omega
    rw [hidx, hshift]

theorem blockCoeff_bounds {e : ℕ → ℕ} (he : ∀ k, 1 ≤ e k) (n L : ℕ) :
    L ≤ (blockCoeff e n L).1 ∧
      (blockCoeff e n L).2.1 + 1 ≤ 2 ^ (blockCoeff e n L).1 ∧
      (1 ≤ L → 1 ≤ (blockCoeff e n L).2.1) := by
  induction L with
  | zero => simp [blockCoeff]
  | succ L ih =>
    rcases ih with ⟨hE, hA, _⟩
    simp only [blockCoeff]
    set r := blockCoeff e n L
    set ek := e (n + L)
    have hek : 1 ≤ ek := he (n + L)
    have h2ek : 2 ≤ 2 ^ ek := by
      have : 2 ^ 1 ≤ 2 ^ ek := Nat.pow_le_pow_right (by omega) hek
      simpa using this
    refine ⟨by omega, ?_, fun _ => by omega⟩
    have hpow : 2 ^ (r.1 + ek) = 2 ^ ek * 2 ^ r.1 := by rw [Nat.pow_add, mul_comm]
    rw [hpow]
    nlinarith

theorem blockCoeff_all_ones {e : ℕ → ℕ} (h1 : ∀ k, e k = 1) (n L : ℕ) :
    (blockCoeff e n L).1 = L ∧
      (blockCoeff e n L).2.1 + 1 = 2 ^ L ∧
      (blockCoeff e n L).2.2 + 2 * L + 2 = 2 * 2 ^ L := by
  induction L with
  | zero => simp [blockCoeff]
  | succ L ih =>
    rcases ih with ⟨hE, hA, hB⟩
    simp only [blockCoeff, h1]
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    refine ⟨by omega, by rw [hpow]; omega, by rw [hpow]; omega⟩

theorem blockCoeff_eval {e : ℕ → ℕ} {h m : ℕ → ℕ}
    (hm : ∀ k, m (k + 1) = m k + 2)
    (hrec : ∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ))
    (n L : ℕ) :
    (h (n + L) : ℚ) =
      (2 : ℚ) ^ (blockCoeff e n L).1 * (h n : ℚ) -
      ((blockCoeff e n L).2.1 : ℚ) * (m n : ℚ) -
      ((blockCoeff e n L).2.2 : ℚ) := by
  have hm_add : ∀ L, m (n + L) = m n + 2 * L := by
    intro L
    induction L with
    | zero => simp
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, hm, ih]
      omega
  induction L with
  | zero =>
    simp [blockCoeff]
  | succ L ih =>
    rw [show n + (L + 1) = (n + L) + 1 by omega, hrec, ih, hm_add]
    simp only [blockCoeff, pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-! ## Section 2: Unique Rational Affine Solution and Exponential-Divergence Forcing -/

/-- The unique affine slope `α(n) = A_P(n) / (2^{E_P(n)} - 1)` for a `P`-periodic exponent
pattern starting at index `n`. -/
def affineSlope (e : ℕ → ℕ) (P n : ℕ) : ℚ :=
  let r := blockCoeff e n P
  (r.2.1 : ℚ) / ((2 : ℚ) ^ r.1 - 1)

/-- The unique affine intercept `β(n) = (B_P(n) + 2 P α(n)) / (2^{E_P(n)} - 1)`. -/
def affineIntercept (e : ℕ → ℕ) (P n : ℕ) : ℚ :=
  let r := blockCoeff e n P
  ((r.2.2 : ℚ) + 2 * (P : ℚ) * affineSlope e P n) / ((2 : ℚ) ^ r.1 - 1)

theorem affineSlope_periodic {e : ℕ → ℕ} {P : ℕ} (hper : ∀ k, e (k + P) = e k)
    (n k : ℕ) : affineSlope e P (n + k * P) = affineSlope e P n := by
  unfold affineSlope
  rw [blockCoeff_periodic hper]

theorem affineIntercept_periodic {e : ℕ → ℕ} {P : ℕ} (hper : ∀ k, e (k + P) = e k)
    (n k : ℕ) : affineIntercept e P (n + k * P) = affineIntercept e P n := by
  unfold affineIntercept
  rw [blockCoeff_periodic hper, affineSlope_periodic hper]

theorem affineSlope_pos_le_one {e : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (n : ℕ) :
    0 < affineSlope e P n ∧ affineSlope e P n ≤ 1 := by
  rcases blockCoeff_bounds he n P with ⟨hE, hA_hi, hA_lo⟩
  have hA1 : 1 ≤ (blockCoeff e n P).2.1 := hA_lo hP
  have h2E : (2 : ℚ) ≤ (2 : ℚ) ^ (blockCoeff e n P).1 := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ (blockCoeff e n P).1 := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hD : (0 : ℚ) < (2 : ℚ) ^ (blockCoeff e n P).1 - 1 := by linarith
  have hA_pos : (0 : ℚ) < ((blockCoeff e n P).2.1 : ℚ) := by exact_mod_cast (by omega : 0 < (blockCoeff e n P).2.1)
  have hA_le : ((blockCoeff e n P).2.1 : ℚ) ≤ (2 : ℚ) ^ (blockCoeff e n P).1 - 1 := by
    have hnat : (blockCoeff e n P).2.1 + 1 ≤ 2 ^ (blockCoeff e n P).1 := hA_hi
    have hq : ((blockCoeff e n P).2.1 : ℚ) + 1 ≤ (2 : ℚ) ^ (blockCoeff e n P).1 := by
      exact_mod_cast hnat
    linarith
  unfold affineSlope
  constructor
  · exact div_pos hA_pos hD
  · exact (div_le_one hD).mpr hA_le

private theorem sq_le_two_pow (k : ℕ) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 4
    · have : m = 3 := by omega
      subst this; decide
    · have ihm := ih (by omega)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hlin : 2 * m + 1 ≤ m * m := by nlinarith
      nlinarith

private theorem exists_linear_lt_exp (C₀ C₁ d : ℚ) (hd : 0 < d) :
    ∃ k : ℕ, C₀ + C₁ * (k : ℚ) < d * (2 : ℚ) ^ k := by
  let B : ℚ := (|C₀| + |C₁| + 1) / d
  let k : ℕ := max 4 (Nat.ceil B + 1)
  refine ⟨k, ?_⟩
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hk_gt : B < (k : ℚ) := by
    have h1 : B ≤ (Nat.ceil B : ℚ) := Nat.le_ceil B
    have h2 : (Nat.ceil B : ℚ) + 1 ≤ (k : ℚ) := by
      exact_mod_cast (le_max_right 4 (Nat.ceil B + 1))
    linarith
  have hdk : |C₀| + |C₁| + 1 < d * (k : ℚ) := by
    have := (div_lt_iff₀ hd).mp hk_gt
    linarith
  have hsq : (k : ℚ) * (k : ℚ) ≤ (2 : ℚ) ^ k := by
    exact_mod_cast sq_le_two_pow k hk4
  have hC0 : C₀ ≤ |C₀| := le_abs_self C₀
  have hC1 : C₁ ≤ |C₁| := le_abs_self C₁
  have hlin1 : C₀ + C₁ * (k : ℚ) ≤ (|C₀| + |C₁| + 1) * (k : ℚ) := by
    have h0 : |C₀| ≤ |C₀| * (k : ℚ) := by nlinarith [abs_nonneg C₀]
    nlinarith [abs_nonneg C₀, abs_nonneg C₁]
  have hlin2 : (|C₀| + |C₁| + 1) * (k : ℚ) < d * (k : ℚ) * (k : ℚ) := by
    nlinarith
  have hlin3 : d * (k : ℚ) * (k : ℚ) ≤ d * (2 : ℚ) ^ k := by
    nlinarith
  linarith

/-- **Exponential-Divergence Forcing:** any bounded (`1 ≤ h_k ≤ m_k`) integer orbit satisfying
the `P`-periodic block-jump recurrence MUST equal the unique affine solution
`h_k = α(k) m_k + β(k)` for every `k : ℕ`. -/
theorem periodic_orbit_eq_affine {e : ℕ → ℕ} {h m : ℕ → ℕ} {P : ℕ}
    (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (hper : ∀ k, e (k + P) = e k)
    (hm : ∀ k, m (k + 1) = m k + 2)
    (hdom : ∀ k, h k ≤ m k)
    (hrec : ∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ))
    (n : ℕ) :
    (h n : ℚ) = affineSlope e P n * (m n : ℚ) + affineIntercept e P n := by
  set r := blockCoeff e n P
  set E := r.1
  set A := r.2.1
  set B := r.2.2
  set α := affineSlope e P n
  set β := affineIntercept e P n
  rcases blockCoeff_bounds he n P with ⟨hE_lo, _, _⟩
  have hE1 : 1 ≤ E := le_trans hP hE_lo
  have h2E : (2 : ℚ) ≤ (2 : ℚ) ^ E := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) hE1
    exact_mod_cast this
  have hD_ne : (2 : ℚ) ^ E - 1 ≠ 0 := by linarith
  have hα_eq : ((2 : ℚ) ^ E - 1) * α = (A : ℚ) := by
    dsimp only [α, affineSlope]
    exact mul_div_cancel₀ _ hD_ne
  have hβ_eq : ((2 : ℚ) ^ E - 1) * β = (B : ℚ) + 2 * (P : ℚ) * α := by
    dsimp only [β, affineIntercept]
    exact mul_div_cancel₀ _ hD_ne
  have hm_step : ∀ k, m (n + k * P) = m n + 2 * P * k := by
    intro k
    have hm_add : ∀ t, m (n + t) = m n + 2 * t := by
      intro t
      induction t with
      | zero => simp
      | succ j ih =>
        rw [show n + (j + 1) = (n + j) + 1 by omega, hm, ih]
        omega
    rw [hm_add]
    ring
  -- Let δ k := h (n + k * P) - (α * m (n + k * P) + β). Show δ k = (2^E)^k * δ 0.
  let δ : ℕ → ℚ := fun k => (h (n + k * P) : ℚ) - (α * (m (n + k * P) : ℚ) + β)
  have hδ_pow : ∀ k, δ k = ((2 : ℚ) ^ E) ^ k * δ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep_h : (h (n + (j + 1) * P) : ℚ) =
          (2 : ℚ) ^ E * (h (n + j * P) : ℚ) - (A : ℚ) * (m (n + j * P) : ℚ) - (B : ℚ) := by
        have hidx : n + (j + 1) * P = (n + j * P) + P := by ring
        rw [hidx, blockCoeff_eval hm hrec (n + j * P) P, blockCoeff_periodic hper n j P]
      have hstep_m : (m (n + (j + 1) * P) : ℚ) = (m (n + j * P) : ℚ) + 2 * (P : ℚ) := by
        rw [hm_step (j + 1), hm_step j]
        push_cast
        ring
      have hstep_δ : δ (j + 1) = (2 : ℚ) ^ E * δ j := by
        dsimp only [δ]
        rw [hstep_h, hstep_m]
        linear_combination (m (n + j * P) : ℚ) * hα_eq + hβ_eq
      rw [hstep_δ, ih, pow_succ']
      ring
  by_contra hne
  have hδ0_ne : δ 0 ≠ 0 := by
    dsimp only [δ]
    simpa [sub_eq_zero] using hne
  have hd_pos : 0 < |δ 0| := abs_pos.mpr hδ0_ne
  rcases affineSlope_pos_le_one hP he n with ⟨hα_pos, hα_le⟩
  rcases exists_linear_lt_exp (2 * (m n : ℚ) + |β|) (4 * (P : ℚ)) |δ 0| hd_pos with ⟨k, hk⟩
  have hpow_ge : (2 : ℚ) ^ k ≤ ((2 : ℚ) ^ E) ^ k :=
    pow_le_pow_left₀ (by norm_num) h2E k
  have h2E_nn : (0 : ℚ) ≤ (2 : ℚ) ^ E := by positivity
  have hδ_lo : |δ 0| * (2 : ℚ) ^ k ≤ |δ k| := by
    rw [hδ_pow k, abs_mul, abs_of_nonneg (pow_nonneg h2E_nn k)]
    nlinarith
  have hδ_hi : |δ k| ≤ 2 * (m n : ℚ) + |β| + 4 * (P : ℚ) * (k : ℚ) := by
    have hM_nonneg : (0 : ℚ) ≤ (m (n + k * P) : ℚ) := Nat.cast_nonneg _
    have hhk_le : (h (n + k * P) : ℚ) ≤ (m (n + k * P) : ℚ) := by exact_mod_cast hdom (n + k * P)
    have hhk_nn : (0 : ℚ) ≤ (h (n + k * P) : ℚ) := Nat.cast_nonneg _
    have hαM : α * (m (n + k * P) : ℚ) ≤ (m (n + k * P) : ℚ) := by nlinarith
    have hαM_nn : 0 ≤ α * (m (n + k * P) : ℚ) := by nlinarith
    have hM_eq : (m (n + k * P) : ℚ) = (m n : ℚ) + 2 * (P : ℚ) * (k : ℚ) := by
      rw [hm_step k]; push_cast; ring
    have habs : |δ k| ≤ (m (n + k * P) : ℚ) + (α * (m (n + k * P) : ℚ) + |β|) := by
      dsimp only [δ]
      rw [abs_le]
      constructor <;> linarith [le_abs_self β, neg_abs_le β]
    linarith
  linarith

/-! ## Section 3: Slope Dynamics, Odd Denominator, and All-Ones Classification -/

/-- Exact step recurrence for `α(n)` along any `P`-periodic exponent pattern. -/
theorem affineSlope_step {e : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k)
    (hper : ∀ k, e (k + P) = e k) (n : ℕ) :
    affineSlope e P (n + 1) = (2 : ℚ) ^ (e n) * affineSlope e P n - 1 := by
  -- Prove the algebraic identity directly on blockCoeff:
  -- blockCoeff e n (P + 1) relates blockCoeff e n P and blockCoeff e (n + 1) P!
  have hbc : ∀ a m, blockCoeff e a (m + 1) =
      ((blockCoeff e a m).1 + e (a + m),
        2 ^ e (a + m) * (blockCoeff e a m).2.1 + 1,
        2 ^ e (a + m) * (blockCoeff e a m).2.2 + 2 * m) := fun _ _ => rfl
  have hrel : ∀ L, (blockCoeff e n (L + 1)).1 = e n + (blockCoeff e (n + 1) L).1 ∧
      (blockCoeff e n (L + 1)).2.1 = (blockCoeff e (n + 1) L).2.1 + 2 ^ (blockCoeff e (n + 1) L).1 := by
    intro L
    induction L with
    | zero => simp [blockCoeff]
    | succ L ih =>
      rcases ih with ⟨h1, h2⟩
      rw [hbc n (L + 1), hbc (n + 1) L]
      dsimp only
      have hidx : n + (L + 1) = (n + 1) + L := by omega
      rw [hidx, h1, h2, Nat.pow_add]
      constructor
      · omega
      · ring
  rcases hrel P with ⟨hE_rel, hA_rel⟩
  -- Also unfold blockCoeff e n (P + 1) at the right end, using e (n + P) = e n:
  have hright : (blockCoeff e n (P + 1)).1 = (blockCoeff e n P).1 + e n ∧
      (blockCoeff e n (P + 1)).2.1 = 2 ^ (e n) * (blockCoeff e n P).2.1 + 1 := by
    simp [blockCoeff, hper n]
  have hE_eq : (blockCoeff e (n + 1) P).1 = (blockCoeff e n P).1 := by omega
  have hA_eq : (blockCoeff e (n + 1) P).2.1 + 2 ^ (blockCoeff e n P).1 =
      2 ^ (e n) * (blockCoeff e n P).2.1 + 1 := by
    rw [← hE_eq, ← hA_rel, hright.2]
  rcases blockCoeff_bounds he n P with ⟨hE_lo, _, _⟩
  have h2E : (2 : ℚ) ≤ (2 : ℚ) ^ (blockCoeff e n P).1 := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ (blockCoeff e n P).1 := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hD_ne : (2 : ℚ) ^ (blockCoeff e n P).1 - 1 ≠ 0 := by linarith
  have hA_q : ((blockCoeff e (n + 1) P).2.1 : ℚ) =
      (2 : ℚ) ^ (e n) * ((blockCoeff e n P).2.1 : ℚ) - ((2 : ℚ) ^ (blockCoeff e n P).1 - 1) := by
    have hq : ((blockCoeff e (n + 1) P).2.1 : ℚ) + (2 : ℚ) ^ (blockCoeff e n P).1 =
        (2 : ℚ) ^ (e n) * ((blockCoeff e n P).2.1 : ℚ) + 1 := by
      exact_mod_cast hA_eq
    linarith
  unfold affineSlope
  dsimp only
  rw [hE_eq, hA_q, sub_div, div_self hD_ne, mul_div_assoc]

theorem exp_eq_of_affineSlope_eq {e : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k)
    (hper : ∀ k, e (k + P) = e k) {n₁ n₂ : ℕ}
    (hα : affineSlope e P n₁ = affineSlope e P n₂) :
    e n₁ = e n₂ := by
  have hbounds : ∀ n, 1 < (2 : ℚ) ^ (e n) * affineSlope e P n ∧
      (2 : ℚ) ^ (e n) * affineSlope e P n ≤ 2 := by
    intro n
    have hstep := affineSlope_step hP he hper n
    rcases affineSlope_pos_le_one hP he (n + 1) with ⟨hlo, hhi⟩
    constructor <;> linarith
  rcases hbounds n₁ with ⟨h1lo, h1hi⟩
  rcases hbounds n₂ with ⟨h2lo, h2hi⟩
  rw [hα] at h1lo h1hi
  rcases affineSlope_pos_le_one hP he n₂ with ⟨hpos, _⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : (2 : ℚ) ^ (e n₁ + 1) ≤ (2 : ℚ) ^ (e n₂) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : e n₁ + 1 ≤ e n₂)
    rw [pow_succ'] at hpow
    nlinarith
  · have hpow : (2 : ℚ) ^ (e n₂ + 1) ≤ (2 : ℚ) ^ (e n₁) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : e n₂ + 1 ≤ e n₁)
    rw [pow_succ'] at hpow
    nlinarith

theorem affineSlope_eq_shift {e : ℕ → ℕ} {P : ℕ} (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k)
    (hper : ∀ k, e (k + P) = e k) {n₁ n₂ : ℕ}
    (hα : affineSlope e P n₁ = affineSlope e P n₂) (j : ℕ) :
    affineSlope e P (n₁ + j) = affineSlope e P (n₂ + j) ∧ e (n₁ + j) = e (n₂ + j) := by
  induction j with
  | zero =>
    simpa using ⟨hα, exp_eq_of_affineSlope_eq hP he hper hα⟩
  | succ k ih =>
    rcases ih with ⟨hαk, hek⟩
    have hnext : affineSlope e P (n₁ + (k + 1)) = affineSlope e P (n₂ + (k + 1)) := by
      rw [show n₁ + (k + 1) = (n₁ + k) + 1 by omega, show n₂ + (k + 1) = (n₂ + k) + 1 by omega,
        affineSlope_step hP he hper, affineSlope_step hP he hper, hαk, hek]
    exact ⟨hnext, exp_eq_of_affineSlope_eq hP he hper hnext⟩

/-- **All-Ones Classification for Periodic Affine Solutions (all lengths `P ≥ 1`):**
if a `P`-periodic exponent pattern `e` (`e k ≥ 1`) admits an integer-valued affine solution
`α(n) m_n + β(n)` at every block `n` (`m_n = m₀ + 2n`), then `e` MUST be the all-ones pattern
`∀ n, e n = 1`, which forces `α(n) = 1` and `β(n) = 2` (so `h_n = m_n + 2 > m_n`, outside the
clock domain `[1, m_n]`). -/
theorem affine_solution_forces_all_ones {e : ℕ → ℕ} {P : ℕ}
    (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (hper : ∀ k, e (k + P) = e k)
    (m₀ : ℕ)
    (hint : ∀ n : ℕ, ∃ z : ℤ,
      (z : ℚ) = affineSlope e P n * ((m₀ + 2 * n : ℕ) : ℚ) + affineIntercept e P n) :
    (∀ n, e n = 1) ∧ (∀ n, affineSlope e P n = 1) ∧ (∀ n, affineIntercept e P n = 2) := by
  set α₀ := affineSlope e P 0
  set q := α₀.den
  rcases blockCoeff_bounds he 0 P with ⟨hE_lo, _, _⟩
  set E := (blockCoeff e 0 P).1
  set A := (blockCoeff e 0 P).2.1
  have h2E_ge : 2 ≤ 2 ^ E := by
    have : 2 ^ 1 ≤ 2 ^ E := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  -- Show q divides 2^E - 1, hence q is odd!
  have hq_dvd_D : q ∣ 2 ^ E - 1 := by
    have hα_def : α₀ = (A : ℚ) / ((2 ^ E - 1 : ℕ) : ℚ) := by
      have h1le : 1 ≤ 2 ^ E := by omega
      rw [Nat.cast_sub h1le]
      simp [α₀, affineSlope, A, E]
    have hq_pos : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α₀.den_nz
    have hD_pos : ((2 ^ E - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcross_q : (α₀.num : ℚ) * ((2 ^ E - 1 : ℕ) : ℚ) = (A : ℚ) * (q : ℚ) := by
      have h1 : α₀ = (α₀.num : ℚ) / (q : ℚ) := (Rat.num_div_den α₀).symm
      rw [h1] at hα_def
      exact (div_eq_div_iff hq_pos hD_pos).mp hα_def
    have hcross_z : α₀.num * ((2 ^ E - 1 : ℕ) : ℤ) = (A : ℤ) * (q : ℤ) := by
      exact_mod_cast hcross_q
    have hnum_pos : 0 < α₀.num := by
      have hpos := (affineSlope_pos_le_one hP he 0).1
      exact Rat.num_pos.mpr hpos
    have hnat : α₀.num.natAbs * (2 ^ E - 1) = A * q := by
      zify
      rw [abs_of_pos hnum_pos]
      exact hcross_z
    have hdvd : q ∣ α₀.num.natAbs * (2 ^ E - 1) := ⟨A, by linarith⟩
    exact (α₀.reduced.symm).dvd_of_dvd_mul_left hdvd
  have hq_odd : Odd q := by
    have hD_odd : Odd (2 ^ E - 1) := by
      have hpow : 2 ^ E = 2 * 2 ^ (E - 1) := by
        conv_lhs => rw [show E = (E - 1) + 1 by omega]
        ring
      refine ⟨2 ^ (E - 1) - 1, ?_⟩
      have hge1 : 1 ≤ 2 ^ (E - 1) := Nat.one_le_two_pow
      omega
    rcases hq_dvd_D with ⟨k, hk⟩
    rcases hD_odd with ⟨m, hm⟩
    refine ⟨q / 2, ?_⟩
    by_contra hne
    have hq_even : 2 ∣ q := by omega
    rcases hq_even with ⟨r, hr⟩
    rw [hr] at hk
    have hmul : 2 * r * k = 2 * (r * k) := by ring
    omega
  -- Split on q = 1 vs q ≥ 3
  by_cases hq1 : q = 1
  · -- Case 1: q = 1 => α₀ = 1 => e n = 1 for all n => α(n) = 1, β(n) = 2
    have hα0_one : α₀ = 1 := by
      rcases affineSlope_pos_le_one hP he 0 with ⟨hlo, hhi⟩
      have hrepr : α₀ = (α₀.num : ℚ) / (q : ℚ) := (Rat.num_div_den α₀).symm
      rw [hq1, Nat.cast_one, div_one] at hrepr
      have hlo' : (0 : ℚ) < (α₀.num : ℚ) := by rw [← hrepr]; exact hlo
      have hhi' : (α₀.num : ℚ) ≤ 1 := by rw [← hrepr]; exact hhi
      have h1 : (0 : ℤ) < α₀.num := by exact_mod_cast hlo'
      have h2 : α₀.num ≤ 1 := by exact_mod_cast hhi'
      have hnum1 : α₀.num = 1 := by omega
      rw [hrepr, hnum1, Int.cast_one]
    have hall : ∀ n, affineSlope e P n = 1 ∧ e n = 1 := by
      intro n
      induction n with
      | zero =>
        refine ⟨hα0_one, ?_⟩
        have hstep := affineSlope_step hP he hper 0
        rcases affineSlope_pos_le_one hP he 1 with ⟨hlo, hhi⟩
        rw [show affineSlope e P 0 = 1 from hα0_one, mul_one] at hstep
        have hlt2 : (2 : ℚ) ^ (e 0) ≤ 2 := by linarith
        have hle1 : e 0 ≤ 1 := by
          by_contra hgt
          have : 2 ^ 2 ≤ 2 ^ (e 0) := Nat.pow_le_pow_right (by omega) (by omega)
          have hq4 : (4 : ℚ) ≤ (2 : ℚ) ^ (e 0) := by exact_mod_cast this
          linarith
        have := he 0
        omega
      | succ k ih =>
        rcases ih with ⟨hαk, hek⟩
        have hα_next : affineSlope e P (k + 1) = 1 := by
          rw [affineSlope_step hP he hper k, hαk, hek]
          norm_num
        refine ⟨hα_next, ?_⟩
        have hstep := affineSlope_step hP he hper (k + 1)
        rcases affineSlope_pos_le_one hP he (k + 2) with ⟨hlo, hhi⟩
        rw [hα_next, mul_one] at hstep
        have hlt2 : (2 : ℚ) ^ (e (k + 1)) ≤ 2 := by linarith
        have hle1 : e (k + 1) ≤ 1 := by
          by_contra hgt
          have : 2 ^ 2 ≤ 2 ^ (e (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
          have hq4 : (4 : ℚ) ≤ (2 : ℚ) ^ (e (k + 1)) := by exact_mod_cast this
          linarith
        have := he (k + 1)
        omega
    refine ⟨fun n => (hall n).2, fun n => (hall n).1, fun n => ?_⟩
    unfold affineIntercept
    dsimp only
    rw [(hall n).1, mul_one]
    rcases blockCoeff_all_ones (fun k => (hall k).2) n P with ⟨hE1, _, hB1⟩
    rw [hE1]
    have h2P : (2 : ℚ) ≤ (2 : ℚ) ^ P := by
      have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by omega) hP
      exact_mod_cast this
    have hD_ne : (2 : ℚ) ^ P - 1 ≠ 0 := by linarith
    have hnum_eq : ((blockCoeff e n P).2.2 : ℚ) + 2 * (P : ℚ) = 2 * ((2 : ℚ) ^ P - 1) := by
      have hq : ((blockCoeff e n P).2.2 : ℚ) + 2 * (P : ℚ) + 2 = 2 * (2 : ℚ) ^ P := by
        exact_mod_cast hB1
      linarith
    rw [hnum_eq, mul_div_cancel_right₀ _ hD_ne]
  · -- Case 2: q ≥ 3 (odd) => impossible by Pigeonhole vs q ∣ P₀!
    exfalso
    have hq_ge3 : 3 ≤ q := by
      rcases hq_odd with ⟨t, ht⟩
      omega
    have hcop2 : Nat.Coprime 2 q := by
      rcases hq_odd with ⟨t, ht⟩
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd 2 q ∣ 2 := Nat.gcd_dvd_left 2 q
      have h2 : Nat.gcd 2 q ∣ q := Nat.gcd_dvd_right 2 q
      have hle : Nat.gcd 2 q ≤ 2 := Nat.le_of_dvd (by omega) h1
      rcases h1 with ⟨a, ha⟩
      rcases h2 with ⟨b, hb⟩
      match hg : Nat.gcd 2 q with
      | 0 => rw [hg] at ha; omega
      | 1 => rfl
      | 2 => rw [hg] at hb; omega
      | _ + 3 => omega
    -- Every α(n) has the exact same reduced denominator q with numerator c_n ∈ [1, q - 1]
    have hnum_seq : ∀ n : ℕ, ∃ c : ℕ, 1 ≤ c ∧ c < q ∧ Nat.Coprime c q ∧
        affineSlope e P n = (c : ℚ) / (q : ℚ) := by
      intro n
      induction n with
      | zero =>
        rcases affineSlope_pos_le_one hP he 0 with ⟨hlo, hhi⟩
        have hnum_pos : 0 < α₀.num := Rat.num_pos.mpr hlo
        set c := α₀.num.natAbs
        have hc_eq : (c : ℤ) = α₀.num := Int.natAbs_of_nonneg (by omega)
        have hrepr : α₀ = (c : ℚ) / (q : ℚ) := by
          have := (Rat.num_div_den α₀).symm
          rw [← hc_eq, Int.cast_natCast] at this
          exact this
        have hc_le : c ≤ q := by
          have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
          have h1 : (c : ℚ) ≤ (q : ℚ) := (div_le_one hq_pos).mp (hrepr ▸ hhi)
          exact_mod_cast h1
        have hc_lt : c < q := by
          by_contra hge
          have hcq : c = q := by omega
          have hcop : Nat.Coprime c q := α₀.reduced
          rw [hcq, Nat.coprime_self] at hcop
          omega
        exact ⟨c, by omega, hc_lt, α₀.reduced, hrepr⟩
      | succ k ih =>
        rcases ih with ⟨c, hc1, hclt, hcop, hαk⟩
        rcases affineSlope_pos_le_one hP he (k + 1) with ⟨hlo, hhi⟩
        have hstep := affineSlope_step hP he hper k
        rw [hαk] at hstep
        have hq_pos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (by omega : 0 < q)
        have hq_ne : (q : ℚ) ≠ 0 := ne_of_gt hq_pos
        have hgt_q : q < 2 ^ (e k) * c := by
          have h1 : (1 : ℚ) < (2 : ℚ) ^ (e k) * (c : ℚ) / (q : ℚ) := by
            rw [mul_div_assoc]; linarith
          have h2 : (q : ℚ) < (2 : ℚ) ^ (e k) * (c : ℚ) := by
            have := (lt_div_iff₀ hq_pos).mp h1
            linarith
          exact_mod_cast h2
        have hle_2q : 2 ^ (e k) * c ≤ 2 * q := by
          have h1 : (2 : ℚ) ^ (e k) * (c : ℚ) / (q : ℚ) ≤ 2 := by
            rw [mul_div_assoc]; linarith
          have h2 : (2 : ℚ) ^ (e k) * (c : ℚ) ≤ 2 * (q : ℚ) := by
            have := (div_le_iff₀ hq_pos).mp h1
            linarith
          exact_mod_cast h2
        set c' := 2 ^ (e k) * c - q
        have hcop_pow : Nat.Coprime (2 ^ (e k) * c) q :=
          (hcop2.pow_left (e k)).mul_left hcop
        have hcop' : Nat.Coprime c' q := by
          have hadd : c' + q = 2 ^ (e k) * c := by omega
          have h1 : Nat.Coprime (c' + q) q := by rw [hadd]; exact hcop_pow
          exact Nat.coprime_add_self_left.mp h1
        have hc'_lt : c' < q := by
          by_contra hge
          have hcq : c' = q := by omega
          have hcop_self : Nat.Coprime c' q := hcop'
          rw [hcq, Nat.coprime_self] at hcop_self
          omega
        refine ⟨c', by omega, hc'_lt, hcop', ?_⟩
        rw [hstep, ← mul_div_assoc, sub_eq_iff_eq_add, div_add_one hq_ne]
        congr 1
        have hnat : c' + q = 2 ^ (e k) * c := by omega
        have hq_eq : (c' : ℚ) + (q : ℚ) = (2 : ℚ) ^ (e k) * (c : ℚ) := by exact_mod_cast hnat
        linarith
    -- Let P₀ be the minimal positive period of affineSlope e P
    have hex_per : ∃ p : ℕ, 1 ≤ p ∧ affineSlope e P p = affineSlope e P 0 := by
      refine ⟨P, hP, ?_⟩
      simpa using affineSlope_periodic hper 0 1
    classical
    let P₀ := Nat.find hex_per
    rcases Nat.find_spec hex_per with ⟨hP₀_pos, hP₀_eq⟩
    -- Every affineSlope e P i for i < P₀ is pairwise distinct!
    have hinj : ∀ i < P₀, ∀ j < P₀, affineSlope e P i = affineSlope e P j → i = j := by
      intro i hi j hj hij
      by_contra hne
      have haux : ∀ u v : ℕ, u < v → v < P₀ → affineSlope e P u = affineSlope e P v → False := by
        intro u v huv hv huv_eq
        have hu_le : u ≤ u * P := Nat.le_mul_of_pos_right u (by omega)
        set t := u * P - u
        have hshift := (affineSlope_eq_shift hP he hper huv_eq t).1
        have hu_t : u + t = 0 + u * P := by omega
        have hv_t : v + t = (v - u) + u * P := by omega
        rw [hu_t, hv_t, affineSlope_periodic hper 0 u, affineSlope_periodic hper (v - u) u] at hshift
        have hmin := Nat.find_min hex_per (show v - u < P₀ by omega)
        exact hmin ⟨by omega, hshift.symm⟩
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact haux i j hlt hj hij
      · exact haux j i hgt hi hij.symm
    -- By Pigeonhole on cSeq : Finset.range P₀ ↪ Finset.Ico 1 q, we get P₀ ≤ q - 1!
    let cSeq : ℕ → ℕ := fun i => (hnum_seq i).choose
    have hcSeq_spec : ∀ i, 1 ≤ cSeq i ∧ cSeq i < q ∧ Nat.Coprime (cSeq i) q ∧
        affineSlope e P i = (cSeq i : ℚ) / (q : ℚ) :=
      fun i => (hnum_seq i).choose_spec
    have hP₀_le : P₀ ≤ q - 1 := by
      have hcard_img : ((Finset.range P₀).image cSeq).card = P₀ := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        have hα_ab : affineSlope e P a = affineSlope e P b := by
          rw [(hcSeq_spec a).2.2.2, (hcSeq_spec b).2.2.2, hab]
        exact hinj a ha b hb hα_ab
      have hsub : (Finset.range P₀).image cSeq ⊆ Finset.Ico 1 q := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact Finset.mem_Ico.mpr ⟨(hcSeq_spec i).1, (hcSeq_spec i).2.1⟩
      have hle := Finset.card_le_card hsub
      rw [hcard_img, Nat.card_Ico] at hle
      exact hle
    -- Meanwhile e is P₀-periodic, so α(P₀) = α(0) AND β(P₀) = β(0)!
    have he_per₀ : ∀ n, e (n + P₀) = e n := by
      intro n
      have := (affineSlope_eq_shift hP he hper hP₀_eq n).2
      simpa [add_comm] using this
    have hβ_P₀ : affineIntercept e P P₀ = affineIntercept e P 0 := by
      unfold affineIntercept
      have hbc : blockCoeff e P₀ P = blockCoeff e 0 P := by
        simpa using blockCoeff_periodic he_per₀ 0 1 P
      rw [hbc, hP₀_eq]
    -- Use integer values at n = 0 and n = P₀ to deduce q ∣ P₀!
    rcases hint 0 with ⟨z₀, hz₀⟩
    rcases hint P₀ with ⟨z₁, hz₁⟩
    rw [hP₀_eq, hβ_P₀] at hz₁
    have hdiff : ((z₁ - z₀ : ℤ) : ℚ) = affineSlope e P 0 * (2 * (P₀ : ℚ)) := by
      push_cast
      rw [hz₁, hz₀]
      push_cast
      ring
    rw [(hcSeq_spec 0).2.2.2] at hdiff
    have hq_ne : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hmul_q : ((z₁ - z₀ : ℤ) : ℚ) * (q : ℚ) = (cSeq 0 : ℚ) * (2 * (P₀ : ℚ)) := by
      rw [hdiff, div_mul_eq_mul_div, div_mul_cancel₀ _ hq_ne]
    have hmul_z : (z₁ - z₀) * (q : ℤ) = ((2 * P₀ * cSeq 0 : ℕ) : ℤ) := by
      have : ((z₁ - z₀ : ℤ) : ℚ) * (q : ℚ) = ((2 * P₀ * cSeq 0 : ℕ) : ℚ) := by
        rw [hmul_q]; push_cast; ring
      exact_mod_cast this
    have hnat : (z₁ - z₀).natAbs * q = 2 * P₀ * cSeq 0 := by
      have habs := congrArg Int.natAbs hmul_z
      simpa [Int.natAbs_mul] using habs
    have hq_dvd1 : q ∣ 2 * P₀ * cSeq 0 := ⟨(z₁ - z₀).natAbs, by linarith⟩
    have hq_dvd2 : q ∣ 2 * P₀ := (hcSeq_spec 0).2.2.1.symm.dvd_of_dvd_mul_right hq_dvd1
    have hq_dvd3 : q ∣ P₀ := hcop2.symm.dvd_of_dvd_mul_left hq_dvd2
    have hq_le : q ≤ P₀ := Nat.le_of_dvd (by omega) hq_dvd3
    omega

/-! ## Section 4: No Periodic Block Pattern and No Periodic Eternal Affine Law -/

/-- **No Periodic Clock-Jump Pattern (all lengths `P ≥ 1`):** there is NO valid clock-jump orbit
`(h_k, m_k)` (`1 ≤ h_k ≤ m_k`, `m_{k+1} = m_k + 2`, `h_{k+1} = 2^{e_k} h_k - m_k`) with a
periodic exponent sequence `e (k + P) = e k` (`e k ≥ 1`). -/
theorem no_periodic_clock_pattern {e : ℕ → ℕ} {h m : ℕ → ℕ} {P : ℕ}
    (hP : 1 ≤ P) (he : ∀ k, 1 ≤ e k) (hper : ∀ k, e (k + P) = e k)
    (hm : ∀ k, m (k + 1) = m k + 2)
    (hdom : ∀ k, h k ≤ m k)
    (hrec : ∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ)) :
    False := by
  have haff : ∀ n, (h n : ℚ) = affineSlope e P n * (m n : ℚ) + affineIntercept e P n :=
    periodic_orbit_eq_affine hP he hper hm hdom hrec
  have hm_form : ∀ n, m n = m 0 + 2 * n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [hm, ih]; omega
  have hint : ∀ n : ℕ, ∃ z : ℤ,
      (z : ℚ) = affineSlope e P n * ((m 0 + 2 * n : ℕ) : ℚ) + affineIntercept e P n := by
    intro n
    refine ⟨(h n : ℤ), ?_⟩
    rw [Int.cast_natCast, ← hm_form n]
    exact haff n
  rcases affine_solution_forces_all_ones hP he hper (m 0) hint with ⟨_, hα1, hβ2⟩
  have h0 := haff 0
  rw [hα1 0, hβ2 0, one_mul] at h0
  have h0_nat : h 0 = m 0 + 2 := by exact_mod_cast h0
  have hdom0 := hdom 0
  omega

-- Same term as Challenge.lean: `blockWrapExp` unfolds to this proof, so the
-- Comparator compares its value.
theorem blockWrapExp_exists (s h : ℕ) : ∃ j : ℕ, s + 1 ≤ max 1 h * 2 ^ j :=
  ⟨s + 1, Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.le_mul_of_pos_left (2 ^ (s + 1)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 h)))⟩

/-- For any `(s, h)`, the unique wrap exponent `j` (satisfying `s + 1 ≤ h * 2^j ≤ 2s + 1` whenever
`1 ≤ h ≤ 2s + 1`). -/
noncomputable def blockWrapExp (s h : ℕ) : ℕ :=
  @Nat.find (fun j => s + 1 ≤ max 1 h * 2 ^ j) (Classical.decPred _) (blockWrapExp_exists s h)

theorem blockWrapExp_spec {s h : ℕ} (hh : 1 ≤ h) (hle : h ≤ 2 * s + 1) :
    s + 1 ≤ h * 2 ^ blockWrapExp s h ∧ h * 2 ^ blockWrapExp s h ≤ 2 * s + 1 := by
  have hmax : max 1 h = h := max_eq_right hh
  have hspec : s + 1 ≤ max 1 h * 2 ^ blockWrapExp s h :=
    @Nat.find_spec (fun j => s + 1 ≤ max 1 h * 2 ^ j) (Classical.decPred _)
      (blockWrapExp_exists s h)
  rw [hmax] at hspec
  refine ⟨hspec, ?_⟩
  cases hj : blockWrapExp s h with
  | zero => simpa [hj] using hle
  | succ k =>
    have hk_not : ¬ s + 1 ≤ max 1 h * 2 ^ k := by
      have hlt : k < blockWrapExp s h := by omega
      exact @Nat.find_min (fun j => s + 1 ≤ max 1 h * 2 ^ j) (Classical.decPred _)
        (blockWrapExp_exists s h) k hlt
    rw [hmax] at hk_not
    have hpow : h * 2 ^ (k + 1) = 2 * (h * 2 ^ k) := by ring
    omega

/-- One block-jump transition `(s, h) ↦ (s + 1, h * 2^(j + 1) - (2s + 1))`. -/
noncomputable def blockJumpState (p : ℕ × ℕ) : ℕ × ℕ :=
  let j := blockWrapExp p.1 p.2
  (p.1 + 1, p.2 * 2 ^ (j + 1) - (2 * p.1 + 1))

/-- The `k`-th block state `(s_k, h_k)` along the `step`-orbit of `n`. -/
noncomputable def orbitBlockState (n k : ℕ) : ℕ × ℕ :=
  blockJumpState^[k] (Nat.sqrt n, leftover n + 1)

/-- The number of `step` applications spent crossing block `k` along `n`'s orbit (`≥ 1`). -/
noncomputable def orbitBlockExp (n k : ℕ) : ℕ :=
  let p := orbitBlockState n k
  blockWrapExp p.1 p.2 + 1

/-- Total number of `step` applications from `n` to reach its `k`-th block state. -/
noncomputable def orbitBlockTime (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => orbitBlockTime n k + orbitBlockExp n k

theorem orbitBlockState_valid (n k : ℕ) :
    (orbitBlockState n k).1 = Nat.sqrt n + k ∧
      1 ≤ (orbitBlockState n k).2 ∧
      (orbitBlockState n k).2 ≤ 2 * (orbitBlockState n k).1 + 1 := by
  induction k with
  | zero =>
    have hlo := leftover_le_two_mul_sqrt n
    refine ⟨by simp [orbitBlockState], by simp [orbitBlockState], ?_⟩
    simp only [orbitBlockState, Function.iterate_zero_apply]
    omega
  | succ k ih =>
    rcases ih with ⟨hs, hh1, hh2⟩
    have hnext : orbitBlockState n (k + 1) = blockJumpState (orbitBlockState n k) := by
      unfold orbitBlockState
      rw [Function.iterate_succ_apply']
    rw [hnext]
    unfold blockJumpState
    dsimp only
    rcases blockWrapExp_spec hh1 hh2 with ⟨hlo, hhi⟩
    have hpow : (orbitBlockState n k).2 * 2 ^ (blockWrapExp (orbitBlockState n k).1 (orbitBlockState n k).2 + 1) =
        2 * ((orbitBlockState n k).2 * 2 ^ blockWrapExp (orbitBlockState n k).1 (orbitBlockState n k).2) := by ring
    refine ⟨by omega, by omega, by omega⟩

theorem step_iterate_orbitBlockTime (n k : ℕ) :
    step^[orbitBlockTime n k] n =
      (orbitBlockState n k).1 * (orbitBlockState n k).1 + ((orbitBlockState n k).2 - 1) := by
  induction k with
  | zero =>
    simp only [orbitBlockTime, orbitBlockState, Function.iterate_zero_apply, Nat.add_sub_cancel]
    exact (sq_add_leftover n).symm
  | succ k ih =>
    rcases orbitBlockState_valid n k with ⟨_, hh1, hh2⟩
    rcases blockWrapExp_spec hh1 hh2 with ⟨hlo, hhi⟩
    have hwrap := (step_iterate_wrap_block (orbitBlockState n k).1 (orbitBlockState n k).2
      (blockWrapExp (orbitBlockState n k).1 (orbitBlockState n k).2) hh1 hlo hhi).1
    have hnext : orbitBlockState n (k + 1) = blockJumpState (orbitBlockState n k) := by
      unfold orbitBlockState
      rw [Function.iterate_succ_apply']
    unfold orbitBlockTime
    rw [add_comm, Function.iterate_add_apply, ih, hnext]
    unfold orbitBlockExp blockJumpState
    dsimp only
    exact hwrap

theorem orbitBlockState_rec (n k : ℕ) :
    ((orbitBlockState n (k + 1)).2 : ℚ) =
      (2 : ℚ) ^ (orbitBlockExp n k) * ((orbitBlockState n k).2 : ℚ) -
      ((2 * (orbitBlockState n k).1 + 1 : ℕ) : ℚ) := by
  rcases orbitBlockState_valid n k with ⟨_, hh1, hh2⟩
  rcases blockWrapExp_spec hh1 hh2 with ⟨hlo, _⟩
  have hnext : orbitBlockState n (k + 1) = blockJumpState (orbitBlockState n k) := by
    unfold orbitBlockState
    rw [Function.iterate_succ_apply']
  rw [hnext]
  unfold blockJumpState orbitBlockExp
  dsimp only
  have hpow : (orbitBlockState n k).2 * 2 ^ (blockWrapExp (orbitBlockState n k).1 (orbitBlockState n k).2 + 1) =
      2 * ((orbitBlockState n k).2 * 2 ^ blockWrapExp (orbitBlockState n k).1 (orbitBlockState n k).2) := by ring
  have hge : 2 * (orbitBlockState n k).1 + 1 ≤
      (orbitBlockState n k).2 * 2 ^ (blockWrapExp (orbitBlockState n k).1 (orbitBlockState n k).2 + 1) := by
    omega
  rw [Nat.cast_sub hge]
  push_cast
  ring

/-- **No Eventually Periodic Block Pattern (Theorem 4):**
for EVERY starting number `n : ℕ`, EVERY start block offset `K : ℕ`, and EVERY period `P ≥ 1`,
the sequence of block-crossing step counts `orbitBlockExp n k` is NOT `P`-periodic from `K`
onward. -/
theorem no_eventually_periodic_block_pattern (n K P : ℕ) (hP : 1 ≤ P) :
    ¬ (∀ k : ℕ, orbitBlockExp n (K + k + P) = orbitBlockExp n (K + k)) := by
  intro hper
  let e : ℕ → ℕ := fun k => orbitBlockExp n (K + k)
  let h : ℕ → ℕ := fun k => (orbitBlockState n (K + k)).2
  let m : ℕ → ℕ := fun k => 2 * (orbitBlockState n (K + k)).1 + 1
  refine no_periodic_clock_pattern (e := e) (h := h) (m := m) hP ?_ ?_ ?_ ?_ ?_
  · intro k; unfold e orbitBlockExp; dsimp only; omega
  · intro k; dsimp only [e]; rw [show K + (k + P) = K + k + P by omega]; exact hper k
  · intro k
    dsimp only [m]
    have h1 := (orbitBlockState_valid n (K + k)).1
    have h2 := (orbitBlockState_valid n (K + (k + 1))).1
    omega
  · intro k
    exact (orbitBlockState_valid n (K + k)).2.2
  · intro k
    dsimp only [e, h, m]
    rw [show K + (k + 1) = (K + k) + 1 by omega]
    exact orbitBlockState_rec n (K + k)

/-- **No Periodic Eternal Affine Family (corollary of Theorem 4):** no orbit of `step` can
eventually follow any periodic exponent pattern `e` (`e (k + P) = e k`) with the clock hand given
by an affine formula `h = α m + β` in the clock size `m` sampled once per period. -/
theorem no_eternal_affine_family (n K P : ℕ) (hP : 1 ≤ P) (α β : ℚ) (e : ℕ → ℕ)
    (hper : ∀ k, e (k + P) = e k)
    (hmatch : ∀ k, orbitBlockExp n (K + k) = e k)
    (_haff : ∀ k, ((orbitBlockState n (K + k * P)).2 : ℚ) =
      α * ((2 * (orbitBlockState n (K + k * P)).1 + 1 : ℕ) : ℚ) + β) :
    False := by
  refine no_eventually_periodic_block_pattern n K P hP (fun k => ?_)
  rw [show K + k + P = K + (k + P) by omega, hmatch (k + P), hmatch k, hper k]

end ClimbToSquare
