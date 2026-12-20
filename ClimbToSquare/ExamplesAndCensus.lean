/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ClimbToSquare.NoEternalAffine

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Examples, Brocard Contrast, Slow Start `2602`, and Pure-Kernel Convergence Census

Pure-kernel (`0 native_decide`, `0 sorry`, `0 set_option`) formal verification of the worked
examples, named slow starts, and exhaustive small-start convergence census (`n < 10,000`) for
`ClimbToSquare`. Extended censuses below `100,001²` and empirical survival-tail statistics
discussed in the companion paper are external computations outside Lean:

1. **Reflected block-jump engine (`doubleJumpAux`, `stepJump`, `runBlocksPow2`):** verified
   sound against `step^[t]` with exact first-landing tracking (`ValidJumpState`) and strict
   eager evaluation of `steps` so thunk depth remains `O(1)` across tens of thousands of blocks.
2. **Worked climbs:** `2 → 4`, `3 → 6 → 9`, `5 → … → 25`,
   `7 → 11 → 14 → 20 → 25` (plus exact clock trace `(4,5) → (3,7) → (6,7) → (5,9) → (1,11)`),
   `15 → … → 361 = 19²` (exact 27 steps), doors `s = 1..7`, and the chain from `0` through
   `70²`.
3. **Brocard contrast from `7`:** exact first 20 steps of `brocardStep`
   from `7` (`7, 10, 11, 13, 17, 18, 20, 24, 32, …`), together with the unconditional proof
   `∀ t, ¬ IsSquare (brocardStep^[t] 7)`.
4. **Slow starts and records:** `18² → 1362²` in exact `2,660` steps, and `2602 = 51² + 1 →
   39252² = 1,540,719,504` in exact `78,220` steps (`51²` in `78,221` steps).
5. **Exhaustive pure-kernel small-start convergence census:** every `n < 10,000`
   reaches a perfect square in `≥ 1` step (with `all_le_3000_land` as an explicit corollary).
-/

@[expose] public section

namespace ClimbToSquare

/-! ## Section 1: Pure-Kernel Reflected Block-Jump Verifier -/

/-- Bounded inside-block doubling loop on clock modulus `m = 2s + 1`: doubles `h` until
`2h > m` and returns `some (2h - m, e + 1)`, or `none` if `fuel` runs out. -/
def doubleJumpAux (m : ℕ) : ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, h, e => if 2 * h ≤ m then none else some (2 * h - m, e + 1)
  | fuel + 1, h, e =>
    if 2 * h ≤ m then doubleJumpAux m fuel (2 * h) (e + 1)
    else some (2 * h - m, e + 1)

theorem doubleJumpAux_sound (s fuel h e h' e' : ℕ)
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2 * s + 1)
    (hres : doubleJumpAux (2 * s + 1) fuel h e = some (h', e')) :
    e < e' ∧
      1 ≤ h' ∧ h' ≤ 2 * (s + 1) + 1 ∧
      step^[e' - e] (s * s + (h - 1)) = (s + 1) * (s + 1) + (h' - 1) ∧
      ∀ i, 1 ≤ i → i < e' - e → ¬ IsSquare (step^[i] (s * s + (h - 1))) := by
  induction fuel generalizing h e with
  | zero =>
    unfold doubleJumpAux at hres
    by_cases hle : 2 * h ≤ 2 * s + 1
    · simp only [hle, ↓reduceIte] at hres; cases hres
    · simp only [hle, ↓reduceIte] at hres
      injection hres with hpair
      have hh' : 2 * h - (2 * s + 1) = h' := congrArg Prod.fst hpair
      have he' : e + 1 = e' := congrArg Prod.snd hpair
      have hdiff : e' - e = 1 := by omega
      refine ⟨by omega, by omega, by omega, ?_, fun i hi1 hi2 => by omega⟩
      rw [hdiff, Function.iterate_one, step_of_ge s (h - 1) (by omega) (by omega)]
      omega
  | succ fuel ih =>
    unfold doubleJumpAux at hres
    by_cases hle : 2 * h ≤ 2 * s + 1
    · simp only [hle, ↓reduceIte] at hres
      have hstep1 : step (s * s + (h - 1)) = s * s + (2 * h - 1) := by
        rw [step_of_lt s (h - 1) (by omega)]
        omega
      have hnsq1 : ¬ IsSquare (s * s + (2 * h - 1)) := by
        rw [isSquare_sq_add_iff s (2 * h - 1) (by omega)]
        omega
      rcases ih (2 * h) (e + 1) (by omega) hle hres with ⟨he_lt, hh'1, hh'2, hiter, hnsq⟩
      refine ⟨by omega, hh'1, hh'2, ?_, ?_⟩
      · have hsplit : e' - e = (e' - (e + 1)) + 1 := by omega
        rw [hsplit, Function.iterate_succ_apply, hstep1]
        exact hiter
      · intro i hi1 hi2
        by_cases hi_eq : i = 1
        · subst hi_eq
          rw [Function.iterate_one, hstep1]
          exact hnsq1
        · have hsplit : i = (i - 1) + 1 := by omega
          rw [hsplit, Function.iterate_succ_apply, hstep1]
          exact hnsq (i - 1) (by omega) (by omega)
    · simp only [hle, ↓reduceIte] at hres
      injection hres with hpair
      have hh' : 2 * h - (2 * s + 1) = h' := congrArg Prod.fst hpair
      have he' : e + 1 = e' := congrArg Prod.snd hpair
      have hdiff : e' - e = 1 := by omega
      refine ⟨by omega, by omega, by omega, ?_, fun i hi1 hi2 => by omega⟩
      rw [hdiff, Function.iterate_one, step_of_ge s (h - 1) (by omega) (by omega)]
      omega

/-- State of the reflected block-jump engine. -/
structure JumpState where
  s : ℕ
  h : ℕ
  steps : ℕ
  landed : Bool
  ok : Bool
  deriving DecidableEq, Repr

/-- Initial block-jump state at `s² + (h - 1)`. -/
def initJumpState (s h : ℕ) : JumpState :=
  ⟨s, h, 0, false, true⟩

/-- Soundness invariant relating a `JumpState` back to `step^[t] n`. -/
def ValidJumpState (n : ℕ) (st : JumpState) : Prop :=
  st.ok = true →
    1 ≤ st.h ∧ st.h ≤ 2 * st.s + 1 ∧
    step^[st.steps] n = st.s * st.s + (st.h - 1) ∧
    (∀ i, 1 ≤ i → i < st.steps → ¬ IsSquare (step^[i] n)) ∧
    (st.landed = true → st.h = 1 ∧ 1 ≤ st.steps) ∧
    (st.landed = false → st.steps = 0 ∨ st.h ≠ 1)

theorem validJumpState_init (s h : ℕ) (hh1 : 1 ≤ h) (hh2 : h ≤ 2 * s + 1) :
    ValidJumpState (s * s + (h - 1)) (initJumpState s h) := by
  intro _
  refine ⟨hh1, hh2, by simp [initJumpState], fun i _ hi2 => by simp [initJumpState] at hi2,
    fun hland => by simp [initJumpState] at hland, fun _ => Or.inl rfl⟩

/-- Advance one block, short-circuiting once landed or failed. Pattern-matching on `st.s + 1`,
`h'`, and `st.steps + e` via `Nat.casesOn` forces eager reduction to concrete numerals on every
block jump so kernel thunk depth stays `O(1)` across thousands of blocks. -/
def stepJump (st : JumpState) : JumpState :=
  if st.landed || !st.ok then st
  else
    match doubleJumpAux (2 * st.s + 1) 32 st.h 0 with
    | none => { st with ok := false }
    | some (h', e) =>
      match st.s + 1, h', st.steps + e with
      | 0, _, _ => { st with ok := false }
      | _ + 1, 0, _ => { st with ok := false }
      | _ + 1, _ + 1, 0 => { st with ok := false }
      | s' + 1, h'' + 1, t' + 1 =>
        { s := s' + 1
          h := h'' + 1
          steps := t' + 1
          landed := (h'' == 0)
          ok := true }

theorem validJumpState_stepJump {n : ℕ} {st : JumpState} (hv : ValidJumpState n st) :
    ValidJumpState n (stepJump st) := by
  unfold stepJump
  by_cases hstop : (st.landed || !st.ok) = true
  · simp only [hstop, ↓reduceIte]
    exact hv
  · have hstopf : (st.landed || !st.ok) = false := Bool.eq_false_iff.mpr hstop
    simp only [hstopf, Bool.false_eq_true, ↓reduceIte]
    have hland : st.landed = false := by cases h1 : st.landed <;> simp [h1] at hstopf ⊢
    have hok : st.ok = true := by cases h2 : st.ok <;> simp [hland, h2] at hstopf ⊢
    rcases hv hok with ⟨hh1, hh2, hiter, hnsq, _, hnotland⟩
    cases hres : doubleJumpAux (2 * st.s + 1) 32 st.h 0 with
    | none =>
      intro hfalse; cases hfalse
    | some p =>
      rcases p with ⟨h', e⟩
      dsimp only
      rcases doubleJumpAux_sound st.s 32 st.h 0 h' e hh1 hh2 hres with
        ⟨he_pos, hh'1, hh'2, hstep_e, hnsq_e⟩
      cases hh' : h' with
      | zero => omega
      | succ h'' =>
        cases hte : st.steps + e with
        | zero => omega
        | succ t' =>
          dsimp only
          intro _
          simp only [Nat.sub_zero] at hstep_e hnsq_e
          have hst_eq : t' + 1 = st.steps + e := hte.symm
          have hh_eq : h'' + 1 = h' := hh'.symm
          refine ⟨by dsimp only; omega, by dsimp only; omega, ?_, ?_, ?_, ?_⟩
          · dsimp only
            rw [hst_eq, add_comm, Function.iterate_add_apply, hiter, hh_eq]
            exact hstep_e
          · intro i hi1 hi2
            dsimp only at hi2 ⊢
            rw [hst_eq] at hi2
            by_cases hlt : i < st.steps
            · exact hnsq i hi1 hlt
            · by_cases heq : i = st.steps
              · subst heq
                have hne1 : st.h ≠ 1 := by
                  rcases hnotland hland with h0 | hne
                  · omega
                  · exact hne
                rw [hiter, isSquare_sq_add_iff st.s (st.h - 1) (by omega)]
                omega
              · have hsplit : i = (i - st.steps) + st.steps := by omega
                rw [hsplit, Function.iterate_add_apply, hiter]
                exact hnsq_e (i - st.steps) (by omega) (by omega)
          · intro hbeq
            dsimp only at hbeq ⊢
            have : h'' = 0 := by simpa using hbeq
            exact ⟨by omega, by omega⟩
          · intro hbeq
            dsimp only at hbeq ⊢
            right
            have : h'' ≠ 0 := by simpa using hbeq
            omega

/-- Short-circuiting binary-tree iteration of `stepJump` up to `2^k` blocks. -/
def runBlocksPow2 : ℕ → JumpState → JumpState
  | 0, st => if st.landed || !st.ok then st else stepJump st
  | k + 1, st =>
    if st.landed || !st.ok then st
    else
      let st' := runBlocksPow2 k st
      if st'.landed || !st'.ok then st' else runBlocksPow2 k st'

theorem validJumpState_runBlocksPow2 (k : ℕ) {n : ℕ} {st : JumpState}
    (hv : ValidJumpState n st) :
    ValidJumpState n (runBlocksPow2 k st) := by
  induction k generalizing st with
  | zero =>
    unfold runBlocksPow2
    by_cases hstop : (st.landed || !st.ok) = true
    · simp only [hstop, ↓reduceIte]; exact hv
    · have hstopf : (st.landed || !st.ok) = false := Bool.eq_false_iff.mpr hstop
      simp only [hstopf, Bool.false_eq_true, ↓reduceIte]; exact validJumpState_stepJump hv
  | succ k ih =>
    unfold runBlocksPow2
    by_cases hstop : (st.landed || !st.ok) = true
    · simp only [hstop, ↓reduceIte]; exact hv
    · have hstopf : (st.landed || !st.ok) = false := Bool.eq_false_iff.mpr hstop
      simp only [hstopf, Bool.false_eq_true, ↓reduceIte]
      have hv1 : ValidJumpState n (runBlocksPow2 k st) := ih hv
      by_cases hstop2 : ((runBlocksPow2 k st).landed || !(runBlocksPow2 k st).ok) = true
      · simp only [hstop2, ↓reduceIte]; exact hv1
      · have hstop2f : ((runBlocksPow2 k st).landed || !(runBlocksPow2 k st).ok) = false :=
          Bool.eq_false_iff.mpr hstop2
        simp only [hstop2f, Bool.false_eq_true, ↓reduceIte]; exact ih hv1

/-- Extract an exact first-landing theorem from any valid `JumpState` with `ok = true` and
`landed = true`. -/
theorem exact_landing_of_validJumpState {n : ℕ} {st : JumpState}
    (hv : ValidJumpState n st) (hok : st.ok = true) (hland : st.landed = true) :
    1 ≤ st.steps ∧
      step^[st.steps] n = st.s * st.s ∧
      ∀ i, 1 ≤ i → i < st.steps → ¬ IsSquare (step^[i] n) := by
  rcases hv hok with ⟨_, _, hiter, hnsq, hland_spec, _⟩
  rcases hland_spec hland with ⟨hh1, hst1⟩
  refine ⟨hst1, ?_, hnsq⟩
  rw [hiter, hh1]
  simp

/-- Check that every even-leftover entry `S² + 2k` for `lo ≤ k < lo + count` reaches a square
within `2^depth` block jumps. -/
def checkEvenBlockSlice (S depth lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 =>
    let st := runBlocksPow2 depth (initJumpState S (2 * (lo + count) + 1))
    (st.ok && st.landed) && checkEvenBlockSlice S depth lo count

theorem checkEvenBlockSlice_sound (S depth lo count : ℕ)
    (hbound : lo + count ≤ S + 1)
    (hchk : checkEvenBlockSlice S depth lo count = true) :
    ∀ k, lo ≤ k → k < lo + count → ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] (S * S + 2 * k)) := by
  induction count with
  | zero => intro k h1 h2; omega
  | succ c ih =>
    unfold checkEvenBlockSlice at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hok, hland⟩, hrest⟩
    intro k hk1 hk2
    by_cases hlt : k < lo + c
    · exact ih (by omega) hrest k hk1 hlt
    · have hk_eq : k = lo + c := by omega
      subst hk_eq
      set h := 2 * (lo + c) + 1
      have hv0 : ValidJumpState (S * S + (h - 1)) (initJumpState S h) :=
        validJumpState_init S h (by omega) (by omega)
      have hv := validJumpState_runBlocksPow2 depth hv0
      rcases exact_landing_of_validJumpState hv hok hland with ⟨ht1, hsq, _⟩
      have hrew : S * S + (h - 1) = S * S + 2 * (lo + c) := by omega
      rw [hrew] at hsq
      exact ⟨_, ht1, ⟨_, hsq.symm⟩⟩

/-! ## Section 2: Worked Hand Examples and Brocard Contrast -/

private theorem step_val_lt {n s d : ℕ} (hn : n = s * s + d) (hd : d < s) :
    step n = s * s + (2 * d + 1) := by
  rw [hn]; exact step_of_lt s d hd

private theorem step_val_ge {n s d : ℕ} (hn : n = s * s + d) (h1 : s ≤ d) (h2 : d ≤ 2 * s) :
    step n = (s + 1) * (s + 1) + (2 * d - 2 * s) := by
  rw [hn]; exact step_of_ge s d h1 h2

private theorem brocard_val_le {n s d : ℕ} (hn : n = s * s + d) (hd : d ≤ s) :
    brocardStep n = s * s + 2 * d := by
  rw [hn]; exact brocardStep_of_le s d hd

private theorem brocard_val_gt {n s d : ℕ} (hn : n = s * s + d) (h1 : s < d) (h2 : d ≤ 2 * s) :
    brocardStep n = (s + 1) * (s + 1) + (2 * d - (2 * s + 1)) := by
  rw [hn]; exact brocardStep_of_gt s d h1 h2

private theorem toClock_val {n s d : ℕ} (hn : n = s * s + d) (hd : d ≤ 2 * s) :
    toClock n = (d + 1, 2 * s + 1) := by
  rw [hn]
  unfold toClock
  rw [sqrt_sq_add_of_le s d hd, leftover_sq_add_of_le s d hd]

private theorem not_isSquare_val {n s d : ℕ} (hn : n = s * s + d) (h1 : 1 ≤ d) (h2 : d ≤ 2 * s) :
    ¬ IsSquare n := by
  rw [hn, isSquare_sq_add_iff s d h2]
  omega

/-- From 2: `2 → 4 = 2²` (1 step). -/
theorem example_climb_2 : step 2 = 4 ∧ step^[1] 2 = 2 * 2 := by
  have h : step 2 = 4 := step_val_ge (s := 1) (d := 1) rfl (by omega) (by omega)
  exact ⟨h, h⟩

/-- From 3: `3 → 6 → 9 = 3²` (2 steps). -/
theorem example_climb_3 :
    step 3 = 6 ∧ step 6 = 9 ∧ step^[2] 3 = 3 * 3 := by
  have h1 : step 3 = 6 := step_val_ge (s := 1) (d := 2) rfl (by omega) (by omega)
  have h2 : step 6 = 9 := step_val_ge (s := 2) (d := 2) rfl (by omega) (by omega)
  exact ⟨h1, h2, by simp [Function.iterate_succ_apply, h1, h2]⟩

/-- From 7 (the builder's example): `7 → 11 → 14 → 20 → 25 = 5²` (4 steps). -/
theorem example_climb_7 :
    [7, step 7, step^[2] 7, step^[3] 7, step^[4] 7] = [7, 11, 14, 20, 25] ∧
      step^[4] 7 = 5 * 5 := by
  have h1 : step 7 = 11 := step_val_ge (s := 2) (d := 3) rfl (by omega) (by omega)
  have h2 : step 11 = 14 := step_val_lt (s := 3) (d := 2) rfl (by omega)
  have h3 : step 14 = 20 := step_val_ge (s := 3) (d := 5) rfl (by omega) (by omega)
  have h4 : step 20 = 25 := step_val_ge (s := 4) (d := 4) rfl (by omega) (by omega)
  simp [Function.iterate_succ_apply, h1, h2, h3, h4]

/-- From 5: `5 → 7 → 11 → 14 → 20 → 25 = 5²` (5 steps). -/
theorem example_climb_5 :
    [5, step 5, step^[2] 5, step^[3] 5, step^[4] 5, step^[5] 5] =
      [5, 7, 11, 14, 20, 25] ∧
      step^[5] 5 = 5 * 5 := by
  have h0 : step 5 = 7 := step_val_lt (s := 2) (d := 1) rfl (by omega)
  have h1 : step 7 = 11 := step_val_ge (s := 2) (d := 3) rfl (by omega) (by omega)
  have h2 : step 11 = 14 := step_val_lt (s := 3) (d := 2) rfl (by omega)
  have h3 : step 14 = 20 := step_val_ge (s := 3) (d := 5) rfl (by omega) (by omega)
  have h4 : step 20 = 25 := step_val_ge (s := 4) (d := 4) rfl (by omega) (by omega)
  simp [Function.iterate_succ_apply, h0, h1, h2, h3, h4]

/-- Clock reading of the climb from 7: `4 of 5 → 3 of 7 → 6 of 7 → 5 of 9 → 1 of 11`. -/
theorem example_clock_7 :
    [toClock 7, toClock (step 7), toClock (step^[2] 7),
      toClock (step^[3] 7), toClock (step^[4] 7)] =
      [(4, 5), (3, 7), (6, 7), (5, 9), (1, 11)] := by
  have h0 : toClock 7 = (4, 5) := toClock_val (s := 2) (d := 3) rfl (by omega)
  simp only [toClock_iterate, toClock_step, h0]
  decide

/-- Doors `s² + s` for `s = 1..7` (`[2, 6, 12, 20, 30, 42, 56]`) step onto `[4, 9, 16, 25, 36, 49, 64]`. -/
theorem example_doors_1_to_7 :
    ([2, 6, 12, 20, 30, 42, 56].map step) = [4, 9, 16, 25, 36, 49, 64] := by
  have h1 : step 2 = 4 := step_door 1
  have h2 : step 6 = 9 := step_door 2
  have h3 : step 12 = 16 := step_door 3
  have h4 : step 20 = 25 := step_door 4
  have h5 : step 30 = 36 := step_door 5
  have h6 : step 42 = 49 := step_door 6
  have h7 : step 56 = 64 := step_door 7
  simp [h1, h2, h3, h4, h5, h6, h7]

/-- From 15: exact 27-step landing on `361 = 19²` (with no earlier square). -/
theorem example_climb_15 :
    step 15 = 22 ∧ step 22 = 29 ∧ step^[26] 15 = 342 ∧ step^[27] 15 = 19 * 19 ∧
      ∀ i, i < 27 → ¬ IsSquare (step^[i] 15) := by
  have hv0 : ValidJumpState (3 * 3 + (7 - 1)) (initJumpState 3 7) :=
    validJumpState_init 3 7 (by omega) (by omega)
  have hv := validJumpState_runBlocksPow2 5 hv0
  have heval : runBlocksPow2 5 (initJumpState 3 7) = ⟨19, 1, 27, true, true⟩ := rfl
  rw [heval] at hv
  rcases exact_landing_of_validJumpState hv rfl rfl with ⟨_, hland, hnsq⟩
  have h15 : 3 * 3 + (7 - 1) = 15 := rfl
  rw [h15] at hland hnsq
  have hs1 : step 15 = 22 := step_val_ge (s := 3) (d := 6) rfl (by omega) (by omega)
  have hs2 : step 22 = 29 := step_val_ge (s := 4) (d := 6) rfl (by omega) (by omega)
  have hs26 : step^[26] 15 = 342 := by
    have hdoor : step 342 = 19 * 19 := step_door 18
    have h27 : step (step^[26] 15) = step^[27] 15 := (Function.iterate_succ_apply' step 26 15).symm
    have heq : step (step^[26] 15) = step 342 := by
      rw [h27, hland, hdoor]
    exact step_injective heq
  refine ⟨hs1, hs2, hs26, hland, fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · exact not_isSquare_val (s := 3) (d := 6) rfl (by omega) (by omega)
  · exact hnsq i hpos hi

/-- Brocard's `+0` walk from 7: exact first 20 steps. -/
theorem example_brocard_from_7_orbit_20 :
    (List.range 21).map (fun t => brocardStep^[t] 7) =
      [7, 10, 11, 13, 17, 18, 20, 24, 32, 39, 42, 48, 60, 71, 78, 92, 103, 106, 112, 124, 127] := by
  have b1 : brocardStep 7 = 10 := brocard_val_gt (s := 2) (d := 3) rfl (by omega) (by omega)
  have b2 : brocardStep 10 = 11 := brocard_val_le (s := 3) (d := 1) rfl (by omega)
  have b3 : brocardStep 11 = 13 := brocard_val_le (s := 3) (d := 2) rfl (by omega)
  have b4 : brocardStep 13 = 17 := brocard_val_gt (s := 3) (d := 4) rfl (by omega) (by omega)
  have b5 : brocardStep 17 = 18 := brocard_val_le (s := 4) (d := 1) rfl (by omega)
  have b6 : brocardStep 18 = 20 := brocard_val_le (s := 4) (d := 2) rfl (by omega)
  have b7 : brocardStep 20 = 24 := brocard_val_le (s := 4) (d := 4) rfl (by omega)
  have b8 : brocardStep 24 = 32 := brocard_val_gt (s := 4) (d := 8) rfl (by omega) (by omega)
  have b9 : brocardStep 32 = 39 := brocard_val_gt (s := 5) (d := 7) rfl (by omega) (by omega)
  have b10 : brocardStep 39 = 42 := brocard_val_le (s := 6) (d := 3) rfl (by omega)
  have b11 : brocardStep 42 = 48 := brocard_val_le (s := 6) (d := 6) rfl (by omega)
  have b12 : brocardStep 48 = 60 := brocard_val_gt (s := 6) (d := 12) rfl (by omega) (by omega)
  have b13 : brocardStep 60 = 71 := brocard_val_gt (s := 7) (d := 11) rfl (by omega) (by omega)
  have b14 : brocardStep 71 = 78 := brocard_val_le (s := 8) (d := 7) rfl (by omega)
  have b15 : brocardStep 78 = 92 := brocard_val_gt (s := 8) (d := 14) rfl (by omega) (by omega)
  have b16 : brocardStep 92 = 103 := brocard_val_gt (s := 9) (d := 11) rfl (by omega) (by omega)
  have b17 : brocardStep 103 = 106 := brocard_val_le (s := 10) (d := 3) rfl (by omega)
  have b18 : brocardStep 106 = 112 := brocard_val_le (s := 10) (d := 6) rfl (by omega)
  have b19 : brocardStep 112 = 124 := brocard_val_gt (s := 10) (d := 12) rfl (by omega) (by omega)
  have b20 : brocardStep 124 = 127 := brocard_val_le (s := 11) (d := 3) rfl (by omega)
  have hrange : List.range 21 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] := rfl
  rw [hrange]
  simp [Function.iterate_succ_apply, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10,
    b11, b12, b13, b14, b15, b16, b17, b18, b19, b20]

/-- Brocard's `+0` walk from 7 never lands on a perfect square at any step `t : ℕ`. -/
theorem example_brocard_from_7_never_square (t : ℕ) :
    ¬ IsSquare (brocardStep^[t] 7) :=
  not_isSquare_brocardStep_iterate (not_isSquare_val (s := 2) (d := 3) rfl (by omega) (by omega)) t

/-- Slow-start witness from `18² = 324`: lands on `1362²` after exactly `2,660` steps. -/
theorem example_record_sq_18 :
    step^[2660] (18 * 18) = 1362 * 1362 ∧
      ∀ i, 1 ≤ i → i < 2660 → ¬ IsSquare (step^[i] (18 * 18)) := by
  have hv0 : ValidJumpState (18 * 18 + (1 - 1)) (initJumpState 18 1) :=
    validJumpState_init 18 1 (by omega) (by omega)
  have hv := validJumpState_runBlocksPow2 11 hv0
  have heval : runBlocksPow2 11 (initJumpState 18 1) = ⟨1362, 1, 2660, true, true⟩ := rfl
  rw [heval] at hv
  rcases exact_landing_of_validJumpState hv rfl rfl with ⟨_, hland, hnsq⟩
  have h18 : 18 * 18 + (1 - 1) = 18 * 18 := rfl
  rw [h18] at hland hnsq
  exact ⟨hland, hnsq⟩

/-- Chain from `0`: timed square visits `0² → 1² → 2² → 5² → 20² → 24² → 70²`
(six timed endpoint equalities; no earlier-hit exclusion is asserted here). -/
theorem example_chain_from_zero_squares :
    step^[1] (0 * 0) = 1 * 1 ∧
      step^[2] (1 * 1) = 2 * 2 ∧
      step^[6] (2 * 2) = 5 * 5 ∧
      step^[31] (5 * 5) = 20 * 20 ∧
      step^[15] (20 * 20) = 24 * 24 ∧
      step^[84] (24 * 24) = 70 * 70 := by
  have h01 : step^[1] (0 * 0) = 1 * 1 := step_door 0
  have h12 : step^[2] (1 * 1) = 2 * 2 := (family_mersenne 1 (le_refl 1)).1
  have h25 : step^[6] (2 * 2) = 5 * 5 := (family_pow2_sub_two 2 (le_refl 2)).1
  have h520 : step^[31] (5 * 5) = 20 * 20 := by
    have hv := validJumpState_runBlocksPow2 5 (validJumpState_init 5 1 (by omega) (by omega))
    have heval : runBlocksPow2 5 (initJumpState 5 1) = ⟨20, 1, 31, true, true⟩ := rfl
    rw [heval] at hv
    exact (exact_landing_of_validJumpState hv rfl rfl).2.1
  have h2024 : step^[15] (20 * 20) = 24 * 24 := by
    have hv := validJumpState_runBlocksPow2 4 (validJumpState_init 20 1 (by omega) (by omega))
    have heval : runBlocksPow2 4 (initJumpState 20 1) = ⟨24, 1, 15, true, true⟩ := rfl
    rw [heval] at hv
    exact (exact_landing_of_validJumpState hv rfl rfl).2.1
  have h2470 : step^[84] (24 * 24) = 70 * 70 := by
    have hv := validJumpState_runBlocksPow2 6 (validJumpState_init 24 1 (by omega) (by omega))
    have heval : runBlocksPow2 6 (initJumpState 24 1) = ⟨70, 1, 84, true, true⟩ := rfl
    rw [heval] at hv
    exact (exact_landing_of_validJumpState hv rfl rfl).2.1
  exact ⟨h01, h12, h25, h520, h2024, h2470⟩

/-! ## Section 3: Slow Start `2602 → 39252²` (`78,220` Steps) and Exhaustive Census `n < 10000` -/

private theorem ckpt_99_187_1 :
    runBlocksPow2 12 (initJumpState 99 187) = ⟨4195, 6769, 8289, false, true⟩ := rfl
private theorem ckpt_99_187_2 :
    runBlocksPow2 12 ⟨4195, 6769, 8289, false, true⟩ = ⟨8291, 13785, 16486, false, true⟩ := rfl
private theorem ckpt_99_187_3 :
    runBlocksPow2 12 ⟨8291, 13785, 16486, false, true⟩ = ⟨12387, 5319, 24612, false, true⟩ := rfl
private theorem ckpt_99_187_4 :
    runBlocksPow2 12 ⟨12387, 5319, 24612, false, true⟩ = ⟨16483, 25303, 32861, false, true⟩ := rfl
private theorem ckpt_99_187_5 :
    runBlocksPow2 12 ⟨16483, 25303, 32861, false, true⟩ = ⟨20579, 13353, 41130, false, true⟩ := rfl
private theorem ckpt_99_187_6 :
    runBlocksPow2 12 ⟨20579, 13353, 41130, false, true⟩ = ⟨24675, 17427, 49209, false, true⟩ := rfl
private theorem ckpt_99_187_7 :
    runBlocksPow2 12 ⟨24675, 17427, 49209, false, true⟩ = ⟨28771, 12847, 57308, false, true⟩ := rfl
private theorem ckpt_99_187_8 :
    runBlocksPow2 12 ⟨28771, 12847, 57308, false, true⟩ = ⟨32867, 331, 65529, false, true⟩ := rfl
private theorem ckpt_99_187_9 :
    runBlocksPow2 12 ⟨32867, 331, 65529, false, true⟩ = ⟨36963, 6027, 73535, false, true⟩ := rfl
private theorem ckpt_99_187_10 :
    runBlocksPow2 12 ⟨36963, 6027, 73535, false, true⟩ = ⟨39252, 1, 78123, true, true⟩ := rfl

/-- Hand `h = 187` at block `99` (`99² + 186 = 9987`) first lands on `39252²` in `78,123` steps. -/
theorem block_99_hand_187_lands :
    step^[78123] (99 * 99 + 186) = 39252 * 39252 ∧
      ∀ i, 1 ≤ i → i < 78123 → ¬ IsSquare (step^[i] (99 * 99 + 186)) := by
  have h0 : ValidJumpState (99 * 99 + (187 - 1)) (initJumpState 99 187) :=
    validJumpState_init 99 187 (by omega) (by omega)
  have h1 := validJumpState_runBlocksPow2 12 h0; rw [ckpt_99_187_1] at h1
  have h2 := validJumpState_runBlocksPow2 12 h1; rw [ckpt_99_187_2] at h2
  have h3 := validJumpState_runBlocksPow2 12 h2; rw [ckpt_99_187_3] at h3
  have h4 := validJumpState_runBlocksPow2 12 h3; rw [ckpt_99_187_4] at h4
  have h5 := validJumpState_runBlocksPow2 12 h4; rw [ckpt_99_187_5] at h5
  have h6 := validJumpState_runBlocksPow2 12 h5; rw [ckpt_99_187_6] at h6
  have h7 := validJumpState_runBlocksPow2 12 h6; rw [ckpt_99_187_7] at h7
  have h8 := validJumpState_runBlocksPow2 12 h7; rw [ckpt_99_187_8] at h8
  have h9 := validJumpState_runBlocksPow2 12 h8; rw [ckpt_99_187_9] at h9
  have h10 := validJumpState_runBlocksPow2 12 h9; rw [ckpt_99_187_10] at h10
  rcases exact_landing_of_validJumpState h10 rfl rfl with ⟨_, hland, hnsq⟩
  exact ⟨hland, hnsq⟩

/-- **Slow Start `2602 = 51² + 1` (pure-kernel certificate):** `2602` takes **exact** `78,220`
steps to first land on `39252² = 1,540,719,504` (with no earlier square along the climb). -/
theorem slow_start_2602 :
    step^[78220] 2602 = 39252 * 39252 ∧
      ∀ i, i < 78220 → ¬ IsSquare (step^[i] 2602) := by
  have hv0 : ValidJumpState (51 * 51 + (2 - 1)) (initJumpState 51 2) :=
    validJumpState_init 51 2 (by omega) (by omega)
  have hv1 := validJumpState_runBlocksPow2 4 (validJumpState_runBlocksPow2 5 hv0)
  have h48 : runBlocksPow2 4 (runBlocksPow2 5 (initJumpState 51 2)) =
      ⟨99, 187, 97, false, true⟩ := rfl
  rw [h48] at hv1
  rcases hv1 rfl with ⟨_, _, h97, hnsq97, _, _⟩
  have h2602 : 51 * 51 + (2 - 1) = 2602 := rfl
  rw [h2602] at h97 hnsq97
  dsimp only at h97 hnsq97
  rcases block_99_hand_187_lands with ⟨hland, hnsq_tail⟩
  refine ⟨?_, fun i hi => ?_⟩
  · have hsplit : 78220 = 78123 + 97 := rfl
    rw [hsplit, Function.iterate_add_apply, h97]
    exact hland
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact not_isSquare_val (s := 51) (d := 1) rfl (by omega) (by omega)
    · by_cases hlt : i < 97
      · exact hnsq97 i hpos hlt
      · by_cases heq : i = 97
        · subst heq
          rw [h97]
          exact not_isSquare_val (s := 99) (d := 186) rfl (by omega) (by omega)
        · have hsplit : i = (i - 97) + 97 := by omega
          rw [hsplit, Function.iterate_add_apply, h97]
          exact hnsq_tail (i - 97) (by omega) (by omega)

/-- **Slow start from `51²`:** `51² = 2601` first lands on `39252²`
after **exact** `78,221` steps. -/
theorem slow_start_sq_51 :
    step^[78221] (51 * 51) = 39252 * 39252 ∧
      ∀ i, 1 ≤ i → i < 78221 → ¬ IsSquare (step^[i] (51 * 51)) := by
  have hstep1 : step (51 * 51) = 2602 := step_val_lt (s := 51) (d := 0) rfl (by omega)
  rcases slow_start_2602 with ⟨hland, hnsq⟩
  refine ⟨?_, fun i hi1 hi2 => ?_⟩
  · rw [show (78221 : ℕ) = 78220 + 1 by omega, Function.iterate_succ_apply, hstep1]
    exact hland
  · rw [show i = (i - 1) + 1 by omega, Function.iterate_succ_apply, hstep1]
    exact hnsq (i - 1) (by omega)

private theorem ckpt_99_133_1 :
    runBlocksPow2 12 (initJumpState 99 133) = ⟨4195, 6201, 8211, false, true⟩ := rfl
private theorem ckpt_99_133_2 :
    runBlocksPow2 12 ⟨4195, 6201, 8211, false, true⟩ = ⟨8291, 15823, 16355, false, true⟩ := rfl
private theorem ckpt_99_133_3 :
    runBlocksPow2 12 ⟨8291, 15823, 16355, false, true⟩ = ⟨11464, 1, 22612, true, true⟩ := rfl

private theorem block_99_hand_133_lands :
    ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] (99 * 99 + 2 * 66)) := by
  have h0 : ValidJumpState (99 * 99 + (133 - 1)) (initJumpState 99 133) :=
    validJumpState_init 99 133 (by omega) (by omega)
  have h1 := validJumpState_runBlocksPow2 12 h0; rw [ckpt_99_133_1] at h1
  have h2 := validJumpState_runBlocksPow2 12 h1; rw [ckpt_99_133_2] at h2
  have h3 := validJumpState_runBlocksPow2 12 h2; rw [ckpt_99_133_3] at h3
  rcases exact_landing_of_validJumpState h3 rfl rfl with ⟨ht1, hland, _⟩
  exact ⟨22612, ht1, ⟨11464, hland.symm⟩⟩

private theorem slice_99_0_25 : checkEvenBlockSlice 99 12 0 25 = true := rfl
private theorem slice_99_25_15 : checkEvenBlockSlice 99 12 25 15 = true := rfl
private theorem slice_99_40_5 : checkEvenBlockSlice 99 12 40 5 = true := rfl
private theorem slice_99_45_11 : checkEvenBlockSlice 99 12 45 11 = true := rfl
private theorem slice_99_56_4 : checkEvenBlockSlice 99 12 56 4 = true := rfl
private theorem slice_99_60_6 : checkEvenBlockSlice 99 12 60 6 = true := rfl
private theorem slice_99_67_15 : checkEvenBlockSlice 99 12 67 15 = true := rfl
private theorem slice_99_82_11 : checkEvenBlockSlice 99 12 82 11 = true := rfl
private theorem slice_99_94_6 : checkEvenBlockSlice 99 12 94 6 = true := rfl

/-- **Exhaustive Pure-Kernel Convergence Census (`0 ≤ n < 10,000`):**
every natural number `n < 100² = 10,000` reaches a perfect square after `≥ 1` step. -/
theorem all_lt_10000_land (n : ℕ) (hn : n < 10000) :
    ∃ t : ℕ, 1 ≤ t ∧ IsSquare (step^[t] n) := by
  refine all_lt_sq_land_of_block_even_land 99 (fun k hk => ?_) n (by omega)
  by_cases h1 : k < 25
  · exact checkEvenBlockSlice_sound 99 12 0 25 (by omega) slice_99_0_25 k (by omega) h1
  · by_cases h2 : k < 40
    · exact checkEvenBlockSlice_sound 99 12 25 15 (by omega) slice_99_25_15 k (by omega) h2
    · by_cases h3 : k < 45
      · exact checkEvenBlockSlice_sound 99 12 40 5 (by omega) slice_99_40_5 k (by omega) h3
      · by_cases h4 : k < 56
        · exact checkEvenBlockSlice_sound 99 12 45 11 (by omega) slice_99_45_11 k (by omega) h4
        · by_cases h5 : k < 60
          · exact checkEvenBlockSlice_sound 99 12 56 4 (by omega) slice_99_56_4 k (by omega) h5
          · by_cases h6 : k < 66
            · exact checkEvenBlockSlice_sound 99 12 60 6 (by omega) slice_99_60_6 k (by omega) h6
            · by_cases h66 : k = 66
              · subst h66; exact block_99_hand_133_lands
              · by_cases h7 : k < 82
                · exact checkEvenBlockSlice_sound 99 12 67 15 (by omega) slice_99_67_15 k (by omega) h7
                · by_cases h8 : k < 93
                  · exact checkEvenBlockSlice_sound 99 12 82 11 (by omega) slice_99_82_11 k (by omega) h8
                  · by_cases h93 : k = 93
                    · subst h93
                      exact ⟨78123, by omega, ⟨39252, block_99_hand_187_lands.1.symm⟩⟩
                    · exact checkEvenBlockSlice_sound 99 12 94 6 (by omega) slice_99_94_6 k (by omega) (by omega)

/-- **Small-Range Corollary (`0 ≤ n ≤ 3000`):** every start `n ≤ 3000` reaches a perfect square. -/
theorem all_le_3000_land (n : ℕ) (hn : n ≤ 3000) :
    ∃ t : ℕ, IsSquare (step^[t] n) := by
  rcases all_lt_10000_land n (by omega) with ⟨t, _, hsq⟩
  exact ⟨t, hsq⟩

end ClimbToSquare
