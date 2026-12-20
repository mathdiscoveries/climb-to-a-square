/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClimbToSquare.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Injectivity, Chain Census, Brocard Contrast, and Shift Conjugacy for `ClimbToSquare`

Formalizes the structural theorems of Propositions 1(4) and 2 of the companion paper:

1. **Injectivity and exact range (Mathieu 1905 / Mathar 2009 / Wenders 2012):**
   explicit left-inverse `prev?`, `step_injective : Function.Injective step`, and exact
   characterization of non-images (`(∀ n, step n ≠ y) ↔ ∃ r ≥ 1, y = r * r - 1`).
2. **Chain decomposition:** every `n : ℕ` lies on a unique chain born at a source `r² - 1`, and
   `ClimbToSquareConjecture` is equivalent to every chain visiting infinitely many squares.
3. **Block chain census / population law (all blocks `s : ℕ`):**
   - Block `s` (`[s², (s + 1)²)`) meets exactly `s + 1` distinct chains — namely all `s + 1`
     chains born at `r² - 1` for `1 ≤ r ≤ s + 1`.
   - Every chain enters block `s` at a unique even leftover `s² + 2k` (`0 ≤ k ≤ s`).
   - Exactly 1 chain leaves block `s` onto the square `(s + 1)²` through the door `s² + s`,
     while the remaining `s` chains enter block `s + 1` at the `s` even leftovers `2, 4, ..., 2s`
     (leaving even leftover `2s + 2`, i.e., `(s + 2)² - 1`, for the newborn chain).
   - Injectivity of the square-to-next-square landing map `N`.
4. **Brocard's `+0` walk (`brocardStep`), the `+2` rule (`plusTwoStep`), and shift conjugacy:**
   - Brocard's walk from any non-square never hits a square (OEIS A094761: eventually constant
     iff starting on a square).
   - The `+2` rule never steps onto a square from any `n : ℕ`.
   - Exact shift conjugacy `step x + 1 = brocardStep (x + 1)` whenever `¬ IsSquare (x + 1)`,
     upgrading to full orbit conjugacy `brocardStep^[t] m = step^[t] (m - 1) + 1` for all `t`
     and every non-square `m ≥ 2`, and exact equivalence of `ClimbToSquareConjecture` with
     "every Brocard walk from a non-square `m ≥ 2` hits some `k² + 1`".
5. **Contrast with `n ↦ n + 2d` (OEIS A094766, Israel):** infinite family of eternal quadratic
   trajectories starting at `k² + k + 1` (`k ≥ 1`) that never hit a square.
-/

@[expose] public section

namespace ClimbToSquare

/-! ## Section 1: Explicit Left-Inverse, Injectivity, and Exact Range -/

/-- Explicit partial inverse of `step`: returns `some n` when `step n = y`, and `none` iff
`y = r² - 1` for some `r ≥ 1`. -/
def prev? (y : ℕ) : Option ℕ :=
  if y = 0 then none
  else
    let s := Nat.sqrt y
    let e := leftover y
    if e % 2 = 1 then some (s * s + e / 2)
    else if e = 2 * s then none
    else some ((s - 1) * (s - 1) + ((s - 1) + e / 2))

/-- Predicate for chain sources (numbers never stepped onto by `step`): `y = r² - 1` (`r ≥ 1`). -/
def IsSource (y : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ y = r * r - 1

theorem prev?_step (n : ℕ) : prev? (step n) = some n := by
  set s := Nat.sqrt n
  set d := leftover n
  have hn : n = s * s + d := (sq_add_leftover n).symm
  have hd : d ≤ 2 * s := leftover_le_two_mul_sqrt n
  have hpos : step n ≠ 0 := by have := step_pos n; omega
  unfold prev?
  simp only [hpos, ↓reduceIte]
  by_cases hlt : d < s
  · have hsq : Nat.sqrt (step n) = s := by rw [hn]; exact sqrt_step_of_lt s d hlt
    have hlo : leftover (step n) = 2 * d + 1 := by rw [hn]; exact leftover_step_of_lt s d hlt
    rw [hsq, hlo]
    have hmod : (2 * d + 1) % 2 = 1 := by omega
    simp only [hmod, ↓reduceIte]
    congr 1
    omega
  · have hge : s ≤ d := by omega
    have hsq : Nat.sqrt (step n) = s + 1 := by rw [hn]; exact sqrt_step_of_ge s d hge hd
    have hlo : leftover (step n) = 2 * d - 2 * s := by
      rw [hn]; exact leftover_step_of_ge s d hge hd
    rw [hsq, hlo]
    have hmod : (2 * d - 2 * s) % 2 ≠ 1 := by omega
    have hne : 2 * d - 2 * s ≠ 2 * (s + 1) := by omega
    simp only [hmod, hne, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    omega

theorem step_of_prev?_eq_some {y n : ℕ} (h : prev? y = some n) : step n = y := by
  unfold prev? at h
  by_cases hy0 : y = 0
  · simp only [hy0, ↓reduceIte] at h; cases h
  · simp only [hy0, ↓reduceIte] at h
    set s := Nat.sqrt y
    set e := leftover y
    have hy : y = s * s + e := (sq_add_leftover y).symm
    have he : e ≤ 2 * s := leftover_le_two_mul_sqrt y
    have hs1 : 1 ≤ s := by
      by_contra hs0
      have : s = 0 := by omega
      have : y = 0 := by rw [hy, this]; omega
      exact hy0 this
    by_cases hodd : e % 2 = 1
    · simp only [hodd, ↓reduceIte] at h
      injection h with hn
      subst hn
      rw [step_of_lt s (e / 2) (by omega), hy]
      omega
    · simp only [hodd, ↓reduceIte] at h
      by_cases htop : e = 2 * s
      · simp only [htop, ↓reduceIte] at h; cases h
      · simp only [htop, ↓reduceIte] at h
        injection h with hn
        subst hn
        have he2 : e / 2 ≤ s - 1 := by omega
        rw [step_of_ge (s - 1) ((s - 1) + e / 2) (by omega) (by omega), hy]
        have hs' : s - 1 + 1 = s := by omega
        rw [hs']
        omega

theorem prev?_eq_none_iff (y : ℕ) : prev? y = none ↔ IsSource y := by
  unfold prev? IsSource
  constructor
  · intro h
    by_cases hy0 : y = 0
    · exact ⟨1, le_refl 1, by omega⟩
    · simp only [hy0, ↓reduceIte] at h
      set s := Nat.sqrt y
      set e := leftover y
      have hy : y = s * s + e := (sq_add_leftover y).symm
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte] at h; cases h
      · simp only [hodd, ↓reduceIte] at h
        by_cases htop : e = 2 * s
        · refine ⟨s + 1, by omega, ?_⟩
          have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
          omega
        · simp only [htop, ↓reduceIte] at h; cases h
  · rintro ⟨r, hr, rfl⟩
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hy0 : r * r - 1 ≠ 0 := by
        have h2 : 2 ≤ r := by omega
        have h4 : 4 ≤ r * r := by nlinarith
        omega
      simp only [hy0, ↓reduceIte]
      set s := r - 1
      have hrs : r = s + 1 := by omega
      have hrew : r * r - 1 = s * s + 2 * s := by
        rw [hrs]
        have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
        omega
      rw [hrew, sqrt_sq_add_of_le s (2 * s) (le_refl _),
        leftover_sq_add_of_le s (2 * s) (le_refl _)]
      have hmod : (2 * s) % 2 ≠ 1 := by omega
      simp only [hmod, ↓reduceIte]

/-- **`step` is strictly injective on `ℕ`** (Mathieu 1905 / Mathar 2009 / Wenders 2012). -/
theorem step_injective : Function.Injective step := by
  intro a b h
  have ha := prev?_step a
  have hb := prev?_step b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

theorem mem_range_step_iff (y : ℕ) : (∃ n : ℕ, step n = y) ↔ prev? y ≠ none := by
  constructor
  · rintro ⟨n, rfl⟩
    rw [prev?_step]
    simp
  · intro h
    cases hp : prev? y with
    | none => exact False.elim (h hp)
    | some n => exact ⟨n, step_of_prev?_eq_some hp⟩

/-- **Exact Non-Image / Chain-Birth Theorem (all `y : ℕ`):** `y` is never stepped onto by `step`
if and only if `y = r² - 1` for some `r ≥ 1` (`0, 3, 8, 15, 24, …`). -/
theorem not_mem_range_step_iff (y : ℕ) :
    (∀ n : ℕ, step n ≠ y) ↔ ∃ r : ℕ, 1 ≤ r ∧ y = r * r - 1 := by
  change (∀ n : ℕ, step n ≠ y) ↔ IsSource y
  rw [← prev?_eq_none_iff]
  constructor
  · intro h
    by_contra hne
    rcases (mem_range_step_iff y).mpr hne with ⟨n, hn⟩
    exact h n hn
  · intro h n hn
    have : prev? y = some n := by rw [← hn, prev?_step]
    rw [h] at this
    cases this

/-- **Exact Non-Image Theorem (`y ≥ 1`):** positive non-images are `r² - 1` for `r ≥ 2`. -/
theorem not_mem_range_step_iff_pos {y : ℕ} (hy : 1 ≤ y) :
    (∀ n : ℕ, step n ≠ y) ↔ ∃ r : ℕ, 2 ≤ r ∧ y = r * r - 1 := by
  rw [not_mem_range_step_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r, ?_, rfl⟩
    by_contra hr2
    have : r = 1 := by omega
    subst this
    omega
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, by omega, rfl⟩

/-- `step n + 1` is never a perfect square (since `step n` is never `r² - 1`). -/
theorem not_isSquare_step_add_one (n : ℕ) : ¬ IsSquare (step n + 1) := by
  rintro ⟨r, hr⟩
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have : r = 0 := by omega
    subst this
    omega
  have heq : step n = r * r - 1 := by omega
  have hno := (not_mem_range_step_iff (step n)).mpr ⟨r, hr1, heq⟩
  exact hno n rfl

/-! ## Section 2: Unique Chain Decomposition -/

/-- The unique chain source `r² - 1` (`r ≥ 1`) of `n`, obtained by walking `prev?` backwards. -/
def chainSource (n : ℕ) : ℕ :=
  match h : prev? n with
  | none => n
  | some p =>
    have : p < n := by
      have hs := step_of_prev?_eq_some h
      have hlt := lt_step p
      omega
    chainSource p
termination_by n

/-- The number of steps from `chainSource n` to `n`. -/
def chainAge (n : ℕ) : ℕ :=
  match h : prev? n with
  | none => 0
  | some p =>
    have : p < n := by
      have hs := step_of_prev?_eq_some h
      have hlt := lt_step p
      omega
    chainAge p + 1
termination_by n

theorem chainSource_of_none {n : ℕ} (h : prev? n = none) : chainSource n = n := by
  rw [chainSource]
  split <;> simp_all

theorem chainSource_of_some {n p : ℕ} (h : prev? n = some p) :
    chainSource n = chainSource p := by
  rw [chainSource]
  split <;> simp_all

theorem chainAge_of_none {n : ℕ} (h : prev? n = none) : chainAge n = 0 := by
  rw [chainAge]
  split <;> simp_all

theorem chainAge_of_some {n p : ℕ} (h : prev? n = some p) :
    chainAge n = chainAge p + 1 := by
  rw [chainAge]
  split <;> simp_all

theorem chainSource_step (n : ℕ) : chainSource (step n) = chainSource n :=
  chainSource_of_some (prev?_step n)

theorem chainSource_step_iterate (n t : ℕ) :
    chainSource (step^[t] n) = chainSource n := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', chainSource_step, ih]

theorem chainAge_step (n : ℕ) : chainAge (step n) = chainAge n + 1 :=
  chainAge_of_some (prev?_step n)

theorem prev?_chainSource (n : ℕ) : prev? (chainSource n) = none := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases hp : prev? n with
    | none => rw [chainSource_of_none hp]; exact hp
    | some p =>
      rw [chainSource_of_some hp]
      have hs := step_of_prev?_eq_some hp
      have hlt : p < n := by have := lt_step p; omega
      exact ih p hlt

theorem isSource_chainSource (n : ℕ) : IsSource (chainSource n) :=
  (prev?_eq_none_iff _).mp (prev?_chainSource n)

theorem step_iterate_chainAge (n : ℕ) :
    step^[chainAge n] (chainSource n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases hp : prev? n with
    | none =>
      rw [chainAge_of_none hp, chainSource_of_none hp]
      rfl
    | some p =>
      rw [chainAge_of_some hp, chainSource_of_some hp, Function.iterate_succ_apply']
      have hs := step_of_prev?_eq_some hp
      have hlt : p < n := by have := lt_step p; omega
      rw [ih p hlt, hs]

theorem chainSource_le (n : ℕ) : chainSource n ≤ n := by
  have h1 := le_step_iterate (chainSource n) (chainAge n)
  rw [step_iterate_chainAge] at h1
  omega

/-- Every natural number `n` has a **unique** representation `n = step^[t] c` from a chain source
`c = r² - 1` (`r ≥ 1`). -/
theorem chain_representation_unique {n c t : ℕ} (hc : IsSource c) (ht : step^[t] c = n) :
    c = chainSource n ∧ t = chainAge n := by
  have hcs : chainSource n = c := by
    rw [← ht, chainSource_step_iterate, chainSource_of_none ((prev?_eq_none_iff c).mpr hc)]
  refine ⟨hcs.symm, ?_⟩
  have h1 : step^[t] c = step^[chainAge n] c := by
    rw [ht, ← hcs, step_iterate_chainAge]
  exact (step_iterate_strictMono c).injective h1

theorem same_chain_iff (a b : ℕ) :
    chainSource a = chainSource b ↔ (∃ t : ℕ, step^[t] a = b) ∨ (∃ t : ℕ, step^[t] b = a) := by
  constructor
  · intro h
    by_cases hle : chainAge a ≤ chainAge b
    · left
      refine ⟨chainAge b - chainAge a, ?_⟩
      have h1 := step_iterate_chainAge a
      have h2 := step_iterate_chainAge b
      calc
        step^[chainAge b - chainAge a] a
            = step^[chainAge b - chainAge a] (step^[chainAge a] (chainSource a)) := by rw [h1]
        _ = step^[chainAge b - chainAge a + chainAge a] (chainSource a) := by
              rw [← Function.iterate_add_apply]
        _ = step^[chainAge b] (chainSource b) := by rw [Nat.sub_add_cancel hle, h]
        _ = b := h2
    · right
      refine ⟨chainAge a - chainAge b, ?_⟩
      have h1 := step_iterate_chainAge a
      have h2 := step_iterate_chainAge b
      calc
        step^[chainAge a - chainAge b] b
            = step^[chainAge a - chainAge b] (step^[chainAge b] (chainSource b)) := by rw [h2]
        _ = step^[chainAge a - chainAge b + chainAge b] (chainSource b) := by
              rw [← Function.iterate_add_apply]
        _ = step^[chainAge a] (chainSource a) := by rw [Nat.sub_add_cancel (by omega), ← h]
        _ = a := h1
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact (chainSource_step_iterate a t).symm
    · exact chainSource_step_iterate b t

/-- `ClimbToSquareConjecture` holds if and only if every chain (starting at
every source `r² - 1`, `r ≥ 1`) passes through infinitely many squares. -/
theorem conjecture_iff_every_chain_infinitely_many_squares :
    ClimbToSquareConjecture ↔
      ∀ r : ℕ, 1 ≤ r → ∀ M : ℕ, ∃ t ≥ M, IsSquare (step^[t] (r * r - 1)) := by
  rw [conjecture_iff_infinitely_many_squares]
  constructor
  · intro h r _ M
    exact h (r * r - 1) M
  · intro h n M
    rcases isSource_chainSource n with ⟨r, hr, hsrc⟩
    rcases h r hr (chainAge n + M) with ⟨t, ht, hsq⟩
    refine ⟨t - chainAge n, by omega, ?_⟩
    have hrepr := step_iterate_chainAge n
    rw [hsrc] at hrepr
    have heq : step^[t - chainAge n] n = step^[t] (r * r - 1) := by
      calc
        step^[t - chainAge n] n
            = step^[t - chainAge n] (step^[chainAge n] (r * r - 1)) := by rw [hrepr]
        _ = step^[t - chainAge n + chainAge n] (r * r - 1) := by rw [← Function.iterate_add_apply]
        _ = step^[t] (r * r - 1) := by rw [Nat.sub_add_cancel (by omega)]
    rw [heq]
    exact hsq

/-! ## Section 3: Block Chain Census / Population Law -/

/-- Block `s`: the `2s + 1` numbers `[s², (s + 1)²)` with square root `s`. -/
def blockFinset (s : ℕ) : Finset ℕ :=
  Finset.Ico (s * s) ((s + 1) * (s + 1))

/-- The `s + 1` even-leftover entries of block `s`: `s² + 2k` for `0 ≤ k ≤ s`. -/
def evenBlockFinset (s : ℕ) : Finset ℕ :=
  (Finset.range (s + 1)).image (fun k => s * s + 2 * k)

/-- The `s + 1` chain sources born in blocks `0..s`: `r² - 1` for `1 ≤ r ≤ s + 1`. -/
def sourceFinset (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (s + 1)).image (fun r => r * r - 1)

theorem mem_blockFinset_iff (s n : ℕ) :
    n ∈ blockFinset s ↔ Nat.sqrt n = s := by
  unfold blockFinset
  rw [Finset.mem_Ico, sqrt_eq_iff]

theorem card_blockFinset (s : ℕ) : (blockFinset s).card = 2 * s + 1 := by
  unfold blockFinset
  rw [Nat.card_Ico]
  have : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by ring
  omega

theorem card_evenBlockFinset (s : ℕ) : (evenBlockFinset s).card = s + 1 := by
  unfold evenBlockFinset
  rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

theorem card_sourceFinset (s : ℕ) : (sourceFinset s).card = s + 1 := by
  unfold sourceFinset
  rw [Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]; omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    have hsq : a * a = b * b := by
      have ha1 : 1 ≤ a * a := by nlinarith
      have hb1 : 1 ≤ b * b := by nlinarith
      omega
    nlinarith

theorem evenBlockFinset_subset_blockFinset (s : ℕ) :
    evenBlockFinset s ⊆ blockFinset s := by
  intro x hx
  unfold evenBlockFinset at hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  rw [mem_blockFinset_iff]
  exact sqrt_sq_add_of_le s (2 * k) (by omega)

/-- Every element `s² + d` of block `s` is reached in `i ≥ 0` inside-block steps from an
even-leftover entry `s² + 2k` (`k ≤ s`) of block `s`. -/
theorem inside_block_entry (s d : ℕ) (hd : d ≤ 2 * s) :
    ∃ k ≤ s, ∃ i : ℕ, step^[i] (s * s + 2 * k) = s * s + d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases heven : d % 2 = 0
    · refine ⟨d / 2, by omega, 0, ?_⟩
      simp only [Function.iterate_zero_apply]
      omega
    · have hd' : d / 2 < d := by omega
      have hd'le : d / 2 ≤ 2 * s := by omega
      rcases ih (d / 2) hd' hd'le with ⟨k, hk, i, hi⟩
      refine ⟨k, hk, i + 1, ?_⟩
      rw [Function.iterate_succ_apply', hi, step_of_lt s (d / 2) (by omega)]
      omega

/-- The `s + 1` even-leftover entries of block `s` lie on pairwise distinct chains. -/
theorem chainSource_injOn_evenBlock (s : ℕ) :
    Set.InjOn chainSource (evenBlockFinset s : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, evenBlockFinset, Finset.mem_image, Finset.mem_range] at ha hb
  rcases ha with ⟨k₁, hk₁, rfl⟩
  rcases hb with ⟨k₂, hk₂, rfl⟩
  have haux : ∀ u v : ℕ, u ≤ s → v ≤ s →
      (∃ t : ℕ, step^[t] (s * s + 2 * u) = s * s + 2 * v) → u = v := by
    intro u v hu hv ⟨t, ht⟩
    cases t with
    | zero =>
      simp only [Function.iterate_zero_apply] at ht
      omega
    | succ t' =>
      rw [Function.iterate_succ_apply'] at ht
      set x := step^[t'] (s * s + 2 * u)
      have hx_lo : s * s ≤ x := by
        have := le_step_iterate (s * s + 2 * u) t'
        omega
      have hx_hi : x < (s + 1) * (s + 1) := by
        have hlt := lt_step x
        rw [ht] at hlt
        have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
        omega
      have hsqx : Nat.sqrt x = s := (sqrt_eq_iff x s).mpr ⟨hx_lo, hx_hi⟩
      set dx := leftover x
      have hx_eq : x = s * s + dx := by rw [← hsqx]; exact (sq_add_leftover x).symm
      have hdx : dx ≤ 2 * s := by rw [← hsqx]; exact leftover_le_two_mul_sqrt x
      have hsq_step : Nat.sqrt (step x) = s := by
        rw [ht]
        exact sqrt_sq_add_of_le s (2 * v) (by omega)
      have hdx_lt : dx < s := by
        by_contra hge
        have : Nat.sqrt (step x) = s + 1 := by
          rw [hx_eq]; exact sqrt_step_of_ge s dx (by omega) hdx
        omega
      have hlo_step : leftover (step x) = 2 * dx + 1 := by
        rw [hx_eq]; exact leftover_step_of_lt s dx hdx_lt
      rw [ht, leftover_sq_add_of_le s (2 * v) (by omega)] at hlo_step
      omega
  rcases (same_chain_iff _ _).mp hab with h | h
  · have := haux k₁ k₂ (by omega) (by omega) h; omega
  · have := haux k₂ k₁ (by omega) (by omega) h; omega

theorem blockFinset_image_chainSource_eq_even (s : ℕ) :
    (blockFinset s).image chainSource = (evenBlockFinset s).image chainSource := by
  apply Finset.Subset.antisymm
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨n, hn, rfl⟩
    rw [mem_blockFinset_iff] at hn
    set d := leftover n
    have hd : d ≤ 2 * s := by rw [← hn]; exact leftover_le_two_mul_sqrt n
    have hn_eq : n = s * s + d := by rw [← hn]; exact (sq_add_leftover n).symm
    rcases inside_block_entry s d hd with ⟨k, hk, i, hi⟩
    refine Finset.mem_image.mpr ⟨s * s + 2 * k, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · rw [hn_eq, ← hi, chainSource_step_iterate]
  · exact Finset.image_subset_image (evenBlockFinset_subset_blockFinset s)

/-- **Population Law (Count):** exactly `s + 1` distinct chains pass through block `s`. -/
theorem card_chains_in_block (s : ℕ) :
    ((blockFinset s).image chainSource).card = s + 1 := by
  rw [blockFinset_image_chainSource_eq_even,
    Finset.card_image_of_injOn (chainSource_injOn_evenBlock s), card_evenBlockFinset]

/-- **Population Law (Exact Identity):** the chains passing through block `s` are precisely the
`s + 1` chains born at `r² - 1` for `1 ≤ r ≤ s + 1`. -/
theorem chains_in_block_eq_sources (s : ℕ) :
    (blockFinset s).image chainSource = sourceFinset s := by
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨n, hn, rfl⟩
    have hlt : n < (s + 1) * (s + 1) := (Finset.mem_Ico.mp hn).2
    have hle : chainSource n ≤ n := chainSource_le n
    rcases isSource_chainSource n with ⟨r, hr, hsrc⟩
    refine Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr, ?_⟩, hsrc.symm⟩
    have hr2 : r * r - 1 < (s + 1) * (s + 1) := by omega
    have hr2' : r * r ≤ (s + 1) * (s + 1) := by omega
    nlinarith
  · rw [card_chains_in_block, card_sourceFinset]

/-- **Unique Lander in Block `s`:** `s² + s` is the unique element of block `s` whose next step
is a perfect square. -/
theorem blockFinset_filter_isSquare_step (s : ℕ) :
    (blockFinset s).filter (fun n => IsSquare (step n)) = {s * s + s} := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_singleton, mem_blockFinset_iff, isSquare_step_iff]
  constructor
  · rintro ⟨hsq, ⟨k, rfl⟩⟩
    rw [sqrt_sq_add_of_le k k (by omega)] at hsq
    rw [hsq]
  · rintro rfl
    exact ⟨sqrt_sq_add_of_le s s (by omega), ⟨s, rfl⟩⟩

theorem card_landers_in_block (s : ℕ) :
    ((blockFinset s).filter (fun n => IsSquare (step n))).card = 1 := by
  rw [blockFinset_filter_isSquare_step, Finset.card_singleton]

/-- **Exact Block Exit Split:** the `s + 1` elements of block `s` that advance to block `s + 1`
are `s² + s + k` (`0 ≤ k ≤ s`); the `k = 0` door lands on `(s + 1)²` (excess `0`) while the
remaining `s` elements (`1 ≤ k ≤ s`) map bijectively onto the `s` even excesses `2` through `2s`
of block `s + 1` (leaving even excess `2s + 2`, i.e., `(s + 2)² - 1`, for the single newly born
chain in block `s + 1`). -/
theorem block_exit_conservation (s : ℕ) :
    ((blockFinset s).filter (fun n => Nat.sqrt (step n) = s + 1)).image step =
      (Finset.range (s + 1)).image (fun k => (s + 1) * (s + 1) + 2 * k) := by
  ext y
  simp only [Finset.mem_image, Finset.mem_filter, mem_blockFinset_iff, Finset.mem_range]
  constructor
  · rintro ⟨n, ⟨hsqn, hsqstep⟩, rfl⟩
    set d := leftover n
    have hn : n = s * s + d := by rw [← hsqn]; exact (sq_add_leftover n).symm
    have hd : d ≤ 2 * s := by rw [← hsqn]; exact leftover_le_two_mul_sqrt n
    have hge : s ≤ d := by
      by_contra hlt
      have : Nat.sqrt (step n) = s := by rw [hn]; exact sqrt_step_of_lt s d (by omega)
      omega
    refine ⟨d - s, by omega, ?_⟩
    rw [hn, step_of_ge s d hge hd]
    omega
  · rintro ⟨k, hk, rfl⟩
    refine ⟨s * s + (s + k), ⟨sqrt_sq_add_of_le s (s + k) (by omega),
      sqrt_step_of_ge s (s + k) (by omega) (by omega)⟩, ?_⟩
    rw [step_of_ge s (s + k) (by omega) (by omega)]
    omega

/-- **Injectivity of the square-to-next-square landing map `N`:** no square receives arrows from
two distinct starting squares. -/
theorem landing_sq_injective {t₁ t₂ k₁ k₂ r : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (h1 : step^[k₁] (t₁ * t₁) = r * r)
    (h2 : step^[k₂] (t₂ * t₂) = r * r)
    (hmin₁ : ∀ i, 1 ≤ i → i < k₁ → ¬ IsSquare (step^[i] (t₁ * t₁)))
    (hmin₂ : ∀ i, 1 ≤ i → i < k₂ → ¬ IsSquare (step^[i] (t₂ * t₂))) :
    t₁ = t₂ ∧ k₁ = k₂ := by
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have heq : step^[k₁] (t₁ * t₁) = step^[k₁] (step^[k₂ - k₁] (t₂ * t₂)) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega), h1, h2]
      have hsq : step^[k₂ - k₁] (t₂ * t₂) = t₁ * t₁ :=
        (step_injective.iterate k₁ heq).symm
      exact hmin₂ (k₂ - k₁) (by omega) (by omega) ⟨t₁, hsq.symm⟩
    · have heq : step^[k₂] (t₂ * t₂) = step^[k₂] (step^[k₁ - k₂] (t₁ * t₁)) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega), h2, h1]
      have hsq : step^[k₁ - k₂] (t₁ * t₁) = t₂ * t₂ :=
        (step_injective.iterate k₂ heq).symm
      exact hmin₁ (k₁ - k₂) (by omega) (by omega) ⟨t₂, hsq.symm⟩
  subst hk_eq
  have hsq : t₁ * t₁ = t₂ * t₂ := step_injective.iterate k₁ (h1.trans h2.symm)
  exact ⟨by nlinarith, rfl⟩

/-! ## Section 4: Brocard's `+0` Walk, the `+2` Rule, and Shift Conjugacy -/

theorem brocardStep_sq (s : ℕ) : brocardStep (s * s) = s * s := by
  rw [brocardStep_def, Nat.sqrt_eq]
  omega

theorem brocardStep_of_le (s d : ℕ) (hd : d ≤ s) :
    brocardStep (s * s + d) = s * s + 2 * d := by
  rw [brocardStep_def, sqrt_sq_add_of_le s d (by omega)]
  omega

theorem brocardStep_of_gt (s d : ℕ) (h1 : s < d) (h2 : d ≤ 2 * s) :
    brocardStep (s * s + d) = (s + 1) * (s + 1) + (2 * d - (2 * s + 1)) := by
  rw [brocardStep_def, sqrt_sq_add_of_le s d h2]
  have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  omega

/-- **Brocard's Walk Never Lands (one step):** from any non-square, `brocardStep n` is not a
perfect square (Brocard 1904 / Putnam 1991 / OEIS A094761). -/
theorem not_isSquare_brocardStep_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) :
    ¬ IsSquare (brocardStep n) := by
  set s := Nat.sqrt n
  set d := leftover n
  have hn_eq : n = s * s + d := (sq_add_leftover n).symm
  have hd : d ≤ 2 * s := leftover_le_two_mul_sqrt n
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have : d = 0 := by omega
    exact hn ((leftover_eq_zero_iff_isSquare n).mp this)
  rw [hn_eq]
  by_cases hle : d ≤ s
  · rw [brocardStep_of_le s d hle, isSquare_sq_add_iff s (2 * d) (by omega)]
    omega
  · rw [brocardStep_of_gt s d (by omega) hd,
      isSquare_sq_add_iff (s + 1) (2 * d - (2 * s + 1)) (by omega)]
    omega

/-- **Brocard's Walk Never Lands (all iterations):** from any non-square `n`, `brocardStep^[t] n`
is never a perfect square for any `t : ℕ`. -/
theorem not_isSquare_brocardStep_iterate {n : ℕ} (hn : ¬ IsSquare n) (t : ℕ) :
    ¬ IsSquare (brocardStep^[t] n) := by
  induction t with
  | zero => simpa using hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact not_isSquare_brocardStep_of_not_isSquare ih

theorem brocardStep_eq_self_iff_isSquare (n : ℕ) :
    brocardStep n = n ↔ IsSquare n := by
  rw [← leftover_eq_zero_iff_isSquare, brocardStep_def]
  unfold leftover
  omega

/-- **OEIS A094761 Characterization:** the Brocard trajectory of `n` is eventually constant
(or ever hits a square) if and only if `n` is already a perfect square. -/
theorem brocardStep_eventually_const_iff_isSquare (n : ℕ) :
    (∃ t : ℕ, brocardStep^[t + 1] n = brocardStep^[t] n) ↔ IsSquare n := by
  constructor
  · rintro ⟨t, ht⟩
    rw [Function.iterate_succ_apply', brocardStep_eq_self_iff_isSquare] at ht
    by_contra hnsq
    exact not_isSquare_brocardStep_iterate hnsq t ht
  · rintro ⟨s, rfl⟩
    refine ⟨0, ?_⟩
    simpa using brocardStep_sq s

/-- **The `+2` Rule Never Lands (one step):** for EVERY `n : ℕ`, `plusTwoStep n` is never a
perfect square. -/
theorem not_isSquare_plusTwoStep (n : ℕ) : ¬ IsSquare (plusTwoStep n) := by
  set s := Nat.sqrt n
  set d := leftover n
  have hd_def : d = n - s * s := rfl
  have hd : d ≤ 2 * s := leftover_le_two_mul_sqrt n
  have hval : plusTwoStep n = s * s + (2 * d + 2) := by
    rw [plusTwoStep_def]
    have hsn : Nat.sqrt n = s := rfl
    rw [hsn]
    have hle : s * s ≤ n := Nat.sqrt_le n
    omega
  rw [hval]
  by_cases hlt : d < s
  · rw [isSquare_sq_add_iff s (2 * d + 2) (by omega)]
    omega
  · have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    have hrew : s * s + (2 * d + 2) = (s + 1) * (s + 1) + (2 * d + 2 - (2 * s + 1)) := by omega
    rw [hrew, isSquare_sq_add_iff (s + 1) (2 * d + 2 - (2 * s + 1)) (by omega)]
    omega

theorem not_isSquare_plusTwoStep_iterate (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ¬ IsSquare (plusTwoStep^[t] n) := by
  cases t with
  | zero => omega
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact not_isSquare_plusTwoStep _

/-- **One-Step Shift Conjugacy:** whenever `x + 1` is not a square, `step x + 1 = brocardStep (x + 1)`. -/
theorem step_add_one_eq_brocardStep {x : ℕ} (hx : ¬ IsSquare (x + 1)) :
    step x + 1 = brocardStep (x + 1) := by
  set s := Nat.sqrt x
  set d := leftover x
  have hd_def : d = x - s * s := rfl
  have hx_eq : x = s * s + d := (sq_add_leftover x).symm
  have hd : d ≤ 2 * s := leftover_le_two_mul_sqrt x
  have hd_lt : d < 2 * s := by
    by_contra hge
    have hd_eq : d = 2 * s := by omega
    have : x + 1 = (s + 1) * (s + 1) := by rw [hx_eq, hd_eq]; ring
    exact hx ⟨s + 1, this.symm⟩
  have hsq1 : Nat.sqrt (x + 1) = s := by
    have : x + 1 = s * s + (d + 1) := by omega
    rw [this]
    exact sqrt_sq_add_of_le s (d + 1) (by omega)
  rw [step_def, brocardStep_def, hsq1]
  have hsx : Nat.sqrt x = s := rfl
  rw [hsx]
  have hle : s * s ≤ x := Nat.sqrt_le x
  omega

/-- **Full Orbit Shift Conjugacy:** for every `x : ℕ` with `¬ IsSquare (x + 1)` and EVERY `t : ℕ`,
`brocardStep^[t] (x + 1) = step^[t] x + 1` (because `step^[k] x + 1` is never a square!). -/
theorem brocardStep_iterate_eq_step_add_one {x : ℕ} (hx : ¬ IsSquare (x + 1)) (t : ℕ) :
    brocardStep^[t] (x + 1) = step^[t] x + 1 := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have hnsq : ¬ IsSquare (step^[k] x + 1) := by
      cases k with
      | zero => simpa using hx
      | succ j =>
        rw [Function.iterate_succ_apply']
        exact not_isSquare_step_add_one _
    exact (step_add_one_eq_brocardStep hnsq).symm

/-- **Conjecture Equivalence in Brocard's Terms:** `ClimbToSquareConjecture` holds if and only if
every Brocard walk from a non-square `m ≥ 2` passes a number of the form `k² + 1`. -/
theorem conjecture_iff_brocard_hits_sq_add_one :
    ClimbToSquareConjecture ↔
      ∀ m : ℕ, 2 ≤ m → ¬ IsSquare m → ∃ t k : ℕ, brocardStep^[t] m = k * k + 1 := by
  constructor
  · intro hconj m hm hnsq
    set x := m - 1
    have hx : x + 1 = m := by omega
    rcases hconj x with ⟨t, ⟨k, hk⟩⟩
    refine ⟨t, k, ?_⟩
    rw [← hx, brocardStep_iterate_eq_step_add_one (by rwa [hx]), hk]
  · intro hbroc n
    set x := step n
    have hx1 : ¬ IsSquare (x + 1) := not_isSquare_step_add_one n
    have hx2 : 2 ≤ x + 1 := by have := step_pos n; omega
    rcases hbroc (x + 1) hx2 hx1 with ⟨t, k, ht⟩
    rw [brocardStep_iterate_eq_step_add_one hx1] at ht
    refine ⟨t + 1, k, ?_⟩
    rw [Function.iterate_succ_apply]
    exact (Nat.add_right_cancel ht).symm

/-! ## Section 5: Contrast with `n ↦ n + 2d` (OEIS A094766, Eternal Quadratic Family) -/

/-- For the neighboring rule `twiceStep (n) = n + 2d` (OEIS A094766, R. Israel), every start
`k² + k + 1` (`k ≥ 1`) follows the eternal quadratic trajectory `(k + t)² + (k + t + 1)`. -/
theorem twiceStep_eternal_orbit (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    twiceStep^[t] (k * k + k + 1) = (k + t) * (k + t) + (k + t + 1) := by
  induction t with
  | zero => simp; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    set s := k + j
    have hs : 1 ≤ s := by omega
    rw [twiceStep_def, sqrt_sq_add_of_le s (s + 1) (by omega)]
    have hsub : s * s + (s + 1) - s * s = s + 1 := by omega
    rw [hsub]
    have : k + (j + 1) = s + 1 := by omega
    rw [this]
    ring

/-- None of the eternal trajectories of `twiceStep` from `k² + k + 1` (`k ≥ 1`) ever reaches a
perfect square. -/
theorem twiceStep_eternal_never_square (k : ℕ) (hk : 1 ≤ k) (t : ℕ) :
    ¬ IsSquare (twiceStep^[t] (k * k + k + 1)) := by
  rw [twiceStep_eternal_orbit k hk t]
  rw [isSquare_sq_add_iff (k + t) (k + t + 1) (by omega)]
  omega

end ClimbToSquare
