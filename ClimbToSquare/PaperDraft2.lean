/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClimbToSquare.ExamplesAndCensus

/-!
# Draft 2 Headline Proposition Bundles for `ClimbToSquare`

Pure-kernel, 100% additive 1-to-1 theorem bundles aligning Draft 2 Propositions 1–3, Theorem 4,
and Proposition 5 with the `ClimbToSquare` library (`147` core theorems + `8` Draft 2 alignment
theorems = `155` audited pure-kernel declarations, `0 sorry`, `0 native_decide`, standard 3 axioms
only). All five upstream library modules (`Defs`, `InjectivityAndChains`, `ExactFamilies`,
`NoEternalAffine`, `ExamplesAndCensus`) remain untouched.
-/

@[expose] public section

namespace ClimbToSquare

/-- The unique landing door `s² + s` of block `s` sits at clock midpoint `(s + 1, 2s + 1)`. -/
theorem toClock_door (s : ℕ) : toClock (s * s + s) = (s + 1, 2 * s + 1) := by
  unfold toClock
  rw [sqrt_sq_add_of_le s s (by omega), leftover_sq_add_of_le s s (by omega)]

/-- Strengthened statement of `conjecture_iff_brocard_hits_sq_add_one` making `1 ≤ k` explicit. -/
theorem conjecture_iff_brocard_hits_sq_add_one_pos :
    ClimbToSquareConjecture ↔
      ∀ m : ℕ, 2 ≤ m → ¬ IsSquare m → ∃ t k : ℕ, 1 ≤ k ∧ brocardStep^[t] m = k * k + 1 := by
  have hle : ∀ n t : ℕ, n ≤ brocardStep^[t] n := by
    intro n t
    induction t with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', brocardStep_def]
      omega
  rw [conjecture_iff_brocard_hits_sq_add_one]
  constructor
  · intro h m hm hnsq
    rcases h m hm hnsq with ⟨t, k, ht⟩
    refine ⟨t, k, ?_, ht⟩
    have hge : m ≤ brocardStep^[t] m := hle m t
    by_contra hk
    have hk0 : k = 0 := by omega
    subst hk0
    omega
  · intro h m hm hnsq
    rcases h m hm hnsq with ⟨t, k, _, ht⟩
    exact ⟨t, k, ht⟩

/-- Positive-start one-block square law (`t ≥ 1`): `t²` reaches `(t + 1)²` iff `t + 1 = 2^j`
for some `j ≥ 1`. -/
theorem one_block_law_sq_pos (t : ℕ) (ht : 1 ≤ t) :
    (∃ k : ℕ, 1 ≤ k ∧ step^[k] (t * t) = (t + 1) * (t + 1)) ↔
      ∃ j : ℕ, 1 ≤ j ∧ t + 1 = 2 ^ j := by
  rw [one_block_law_sq]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, hj⟩
    by_contra hj0
    have h0 : j = 0 := by omega
    subst h0
    simp at hj
    omega
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- **Draft 2 Proposition 1 (Monotonicity, Unique Landing Door, Clock Form, Brocard Shift, and
Neighbouring-Map Contrasts):** exact 1-to-1 conjunction of all parts of Proposition 1. -/
theorem paper_prop1_structure :
    (∀ n : ℕ, n < step n) ∧
    (∀ n t : ℕ, 0 < t → step^[t] n ≠ n) ∧
    (∀ n : ℕ, IsSquare (step n) ↔ leftover n = Nat.sqrt n) ∧
    (∀ n : ℕ, IsSquare (step n) ↔ ∃ s : ℕ, n = s * s + s) ∧
    (∀ s : ℕ, step (s * s + s) = (s + 1) * (s + 1)) ∧
    (∀ n : ℕ, step n ≠ 0) ∧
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
    (ClimbToSquareConjecture ↔
      ∀ m : ℕ, 2 ≤ m → ¬ IsSquare m → ∃ t k : ℕ, 1 ≤ k ∧ brocardStep^[t] m = k * k + 1) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ t : ℕ,
      twiceStep^[t] (k * k + k + 1) = (k + t) * (k + t) + (k + t + 1) ∧
      ¬ IsSquare (twiceStep^[t] (k * k + k + 1))) := by
  refine ⟨lt_step, fun n _ ht => no_cycles n ht, isSquare_step_iff_leftover_eq_sqrt,
    isSquare_step_iff, step_door, fun n => by have := step_pos n; omega,
    toClock_valid, fromClock_toClock, fun _ _ h1 h2 hm => toClock_fromClock h1 h2 hm,
    toClock_step, isSquare_iff_clock_hand_one, toClock_door,
    fun _ hx => step_add_one_eq_brocardStep hx,
    fun _ hn t => not_isSquare_brocardStep_iterate hn t,
    not_isSquare_plusTwoStep,
    fun _ hx t => brocardStep_iterate_eq_step_add_one hx t,
    conjecture_iff_brocard_hits_sq_add_one_pos,
    fun k hk t => ⟨twiceStep_eternal_orbit k hk t, twiceStep_eternal_never_square k hk t⟩⟩

/-- **Draft 2 Proposition 2 (Injectivity, Chain Decomposition, Block Census, and Induced Square
Map):** exact 1-to-1 conjunction of all parts of Proposition 2, stated purely in terms of `step`,
`IsSource`, `blockFinset`, `sourceFinset`, and `IsSquare`. -/
theorem paper_prop2_chains_blocks :
    Function.Injective step ∧
    (∀ y : ℕ, (∀ n : ℕ, step n ≠ y) ↔ ∃ r : ℕ, 1 ≤ r ∧ y = r * r - 1) ∧
    (∀ n : ℕ, ∃! p : ℕ × ℕ, IsSource p.1 ∧ step^[p.2] p.1 = n) ∧
    (∀ s c : ℕ, (IsSource c ∧ ∃ n ∈ blockFinset s, ∃ t : ℕ, step^[t] c = n) ↔
      c ∈ sourceFinset s) ∧
    (∀ s : ℕ, (sourceFinset s).card = s + 1) ∧
    (∀ s c : ℕ, c ∈ sourceFinset s →
      ∃! k : ℕ, k ≤ s ∧ ∃ t : ℕ, step^[t] c = s * s + 2 * k) ∧
    (∀ s d : ℕ, d ≤ 2 * s → ∃ k ≤ s, ∃ i : ℕ, step^[i] (s * s + 2 * k) = s * s + d) ∧
    (∀ s k₁ k₂ : ℕ, k₁ ≤ s → k₂ ≤ s → ∀ c : ℕ, IsSource c →
      (∃ t₁ : ℕ, step^[t₁] c = s * s + 2 * k₁) →
      (∃ t₂ : ℕ, step^[t₂] c = s * s + 2 * k₂) → k₁ = k₂) ∧
    (∀ n : ℕ, Nat.sqrt (step n) = Nat.sqrt n ∨ Nat.sqrt (step n) = Nat.sqrt n + 1) ∧
    (∀ s : ℕ, ((blockFinset s).filter (fun n => Nat.sqrt (step n) = s + 1)).image step =
      (Finset.range (s + 1)).image (fun k => (s + 1) * (s + 1) + 2 * k)) ∧
    (∀ s : ℕ, (blockFinset s).filter (fun n => IsSquare (step n)) = {s * s + s}) ∧
    (∀ s : ℕ, ∃! k : ℕ, k ≤ s ∧ ∃ j : ℕ, (2 * k + 1) * 2 ^ j = s + 1) ∧
    (ClimbToSquareConjecture ↔
      ∀ r : ℕ, 1 ≤ r → ∀ M : ℕ, ∃ t ≥ M, IsSquare (step^[t] (r * r - 1))) ∧
    (∀ t₁ t₂ k₁ k₂ r : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
      step^[k₁] (t₁ * t₁) = r * r → step^[k₂] (t₂ * t₂) = r * r →
      (∀ i, 1 ≤ i → i < k₁ → ¬ IsSquare (step^[i] (t₁ * t₁))) →
      (∀ i, 1 ≤ i → i < k₂ → ¬ IsSquare (step^[i] (t₂ * t₂))) →
      t₁ = t₂ ∧ k₁ = k₂) := by
  refine ⟨step_injective, not_mem_range_step_iff, ?_, ?_, card_sourceFinset, ?_,
    inside_block_entry, ?_, sqrt_step_eq_or_succ, block_exit_conservation,
    blockFinset_filter_isSquare_step, exists_unique_even_entry_landing_in_block,
    conjecture_iff_every_chain_infinitely_many_squares,
    fun _ _ _ _ _ hk1 hk2 h1 h2 hm1 hm2 => landing_sq_injective hk1 hk2 h1 h2 hm1 hm2⟩
  · intro n
    refine ⟨(chainSource n, chainAge n), ⟨isSource_chainSource n, step_iterate_chainAge n⟩, ?_⟩
    rintro ⟨c, t⟩ ⟨hc, ht⟩
    have hu := chain_representation_unique hc ht
    exact Prod.ext hu.1 hu.2
  · intro s c
    constructor
    · rintro ⟨hc, n, hn, t, ht⟩
      rw [← chains_in_block_eq_sources s]
      exact Finset.mem_image.mpr ⟨n, hn, (chain_representation_unique hc ht).1.symm⟩
    · intro hc
      rw [← chains_in_block_eq_sources s] at hc
      rcases Finset.mem_image.mp hc with ⟨n, hn, rfl⟩
      exact ⟨isSource_chainSource n, n, hn, chainAge n, step_iterate_chainAge n⟩
  · intro s c hc
    have hsrc : IsSource c := by
      rcases Finset.mem_image.mp hc with ⟨r, hr, rfl⟩
      rw [Finset.mem_Icc] at hr
      exact ⟨r, hr.1, rfl⟩
    rw [← chains_in_block_eq_sources s, blockFinset_image_chainSource_eq_even s] at hc
    rcases Finset.mem_image.mp hc with ⟨x, hx, hcs⟩
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    refine ⟨k, ⟨by omega, chainAge (s * s + 2 * k), ?_⟩, ?_⟩
    · rw [← hcs]
      exact step_iterate_chainAge (s * s + 2 * k)
    · rintro k' ⟨hk', t', ht'⟩
      have h1 := (chain_representation_unique hsrc ht').1
      have hmem1 : s * s + 2 * k' ∈ (evenBlockFinset s : Set ℕ) :=
        Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (by omega), rfl⟩
      have hmem2 : s * s + 2 * k ∈ (evenBlockFinset s : Set ℕ) :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
      have heq := chainSource_injOn_evenBlock s hmem1 hmem2 (h1.symm.trans hcs.symm)
      omega
  · intro s k₁ k₂ hk₁ hk₂ c hc ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    have h1 := (chain_representation_unique hc ht₁).1
    have h2 := (chain_representation_unique hc ht₂).1
    have hmem1 : s * s + 2 * k₁ ∈ (evenBlockFinset s : Set ℕ) :=
      Finset.mem_image.mpr ⟨k₁, Finset.mem_range.mpr (by omega), rfl⟩
    have hmem2 : s * s + 2 * k₂ ∈ (evenBlockFinset s : Set ℕ) :=
      Finset.mem_image.mpr ⟨k₂, Finset.mem_range.mpr (by omega), rfl⟩
    have heq := chainSource_injOn_evenBlock s hmem1 hmem2 (h1.symm.trans h2)
    omega

/-- **Draft 2 Proposition 3 (One-Block Landing Criterion and Explicit Infinite Families):**
exact 1-to-1 conjunction of all parts of Proposition 3. -/
theorem paper_prop3_exact_families :
    (∀ s d : ℕ, d ≤ 2 * s →
      ((∃ t : ℕ, 1 ≤ t ∧ step^[t] (s * s + d) = (s + 1) * (s + 1)) ↔
        ∃ j : ℕ, (d + 1) * 2 ^ j = s + 1)) ∧
    (∀ t : ℕ, 1 ≤ t →
      ((∃ k : ℕ, 1 ≤ k ∧ step^[k] (t * t) = (t + 1) * (t + 1)) ↔
        ∃ j : ℕ, 1 ≤ j ∧ t + 1 = 2 ^ j)) ∧
    (∀ k : ℕ, 1 ≤ k →
      step^[k + 1] ((2 ^ k - 1) * (2 ^ k - 1)) = 2 ^ k * 2 ^ k ∧
      ∀ i, 1 ≤ i → i < k + 1 → ¬ IsSquare (step^[i] ((2 ^ k - 1) * (2 ^ k - 1)))) ∧
    (∀ k : ℕ, 2 ≤ k →
      step^[2 * k + 2] ((2 ^ k - 2) * (2 ^ k - 2)) = (2 ^ k + 1) * (2 ^ k + 1) ∧
      ∀ i, 1 ≤ i → i < 2 * k + 2 → ¬ IsSquare (step^[i] ((2 ^ k - 2) * (2 ^ k - 2)))) ∧
    (∀ k : ℕ, 2 ≤ k →
      step^[k] ((2 ^ k - k) * (2 ^ k - k) - 1) = (2 ^ k - 1) * (2 ^ k - 1) ∧
      ∀ i, i < k → ¬ IsSquare (step^[i] ((2 ^ k - k) * (2 ^ k - k) - 1))) :=
  ⟨one_block_law, one_block_law_sq_pos, family_mersenne, family_pow2_sub_two,
    family_deficit_source⟩

/-- **Draft 2 Theorem 4 (Non-Existence of Eventually Periodic Branch Patterns and Periodic Eternal
Affine Laws):** exact 1-to-1 conjunction of all clauses of Theorem 4. -/
theorem paper_thm4_no_periodic_branch_pattern :
    (∀ n K P : ℕ, 1 ≤ P →
      ¬ (∀ k : ℕ, orbitBlockExp n (K + k + P) = orbitBlockExp n (K + k))) ∧
    (∀ (e h m : ℕ → ℕ) (P : ℕ), 1 ≤ P → (∀ k, 1 ≤ e k) → (∀ k, e (k + P) = e k) →
      (∀ k, m (k + 1) = m k + 2) → (∀ k, h k ≤ m k) →
      (∀ k, (h (k + 1) : ℚ) = (2 : ℚ) ^ (e k) * (h k : ℚ) - (m k : ℚ)) → False) ∧
    (∀ (n K P : ℕ), 1 ≤ P → ∀ (α β : ℚ) (e : ℕ → ℕ),
      (∀ k, e (k + P) = e k) →
      (∀ k, orbitBlockExp n (K + k) = e k) →
      (∀ k, ((orbitBlockState n (K + k * P)).2 : ℚ) =
        α * ((2 * (orbitBlockState n (K + k * P)).1 + 1 : ℕ) : ℚ) + β) → False) :=
  ⟨no_eventually_periodic_block_pattern,
    fun _ _ _ _ hP he hper hm hdom hrec => no_periodic_clock_pattern hP he hper hm hdom hrec,
    fun n K P hP α β e hper hmatch haff =>
      no_eternal_affine_family n K P hP α β e hper hmatch haff⟩

/-- **Draft 2 Proposition 5 (Pure-Kernel Worked Climbs, Slow Start `2,602`, and Exhaustive
Convergence Below `10,000`):** exact 1-to-1 conjunction of all parts of Proposition 5. -/
theorem paper_prop5_kernel_verification :
    (∀ n : ℕ, n < 10000 → ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] n)) ∧
    (∀ n : ℕ, n ≤ 3000 → ∃ t : ℕ, IsSquare (step^[t] n)) ∧
    (step^[78220] 2602 = 39252 * 39252 ∧ ∀ i, i < 78220 → ¬ IsSquare (step^[i] 2602)) ∧
    (step^[78221] (51 * 51) = 39252 * 39252 ∧
      ∀ i, 1 ≤ i → i < 78221 → ¬ IsSquare (step^[i] (51 * 51))) ∧
    (step^[2660] (18 * 18) = 1362 * 1362 ∧
      ∀ i, 1 ≤ i → i < 2660 → ¬ IsSquare (step^[i] (18 * 18))) ∧
    (step 2 = 4 ∧ step^[1] 2 = 2 * 2) ∧
    (step 3 = 6 ∧ step 6 = 9 ∧ step^[2] 3 = 3 * 3) ∧
    ([5, step 5, step^[2] 5, step^[3] 5, step^[4] 5, step^[5] 5] = [5, 7, 11, 14, 20, 25] ∧
      step^[5] 5 = 5 * 5) ∧
    ([7, step 7, step^[2] 7, step^[3] 7, step^[4] 7] = [7, 11, 14, 20, 25] ∧
      step^[4] 7 = 5 * 5) ∧
    ([toClock 7, toClock (step 7), toClock (step^[2] 7),
      toClock (step^[3] 7), toClock (step^[4] 7)] =
      [(4, 5), (3, 7), (6, 7), (5, 9), (1, 11)]) ∧
    (([2, 6, 12, 20, 30, 42, 56].map step) = [4, 9, 16, 25, 36, 49, 64]) ∧
    (step 15 = 22 ∧ step 22 = 29 ∧ step^[26] 15 = 342 ∧ step^[27] 15 = 19 * 19 ∧
      ∀ i, i < 27 → ¬ IsSquare (step^[i] 15)) ∧
    ((List.range 21).map (fun t => brocardStep^[t] 7) =
      [7, 10, 11, 13, 17, 18, 20, 24, 32, 39, 42, 48, 60, 71, 78, 92, 103, 106, 112, 124, 127]) ∧
    (∀ t : ℕ, ¬ IsSquare (brocardStep^[t] 7)) ∧
    (step^[1] (0 * 0) = 1 * 1 ∧ step^[2] (1 * 1) = 2 * 2 ∧ step^[6] (2 * 2) = 5 * 5 ∧
      step^[31] (5 * 5) = 20 * 20 ∧ step^[15] (20 * 20) = 24 * 24 ∧ step^[84] (24 * 24) = 70 * 70) :=
  ⟨all_lt_10000_land, all_le_3000_land, slow_start_2602, slow_start_sq_51, example_record_sq_18,
    example_climb_2, example_climb_3, example_climb_5, example_climb_7, example_clock_7,
    example_doors_1_to_7, example_climb_15, example_brocard_from_7_orbit_20,
    example_brocard_from_7_never_square, example_chain_from_zero_squares⟩

end ClimbToSquare
