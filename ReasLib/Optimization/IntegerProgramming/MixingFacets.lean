/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MixingValidity
public import ReasLib.Optimization.Constraints.ExposedFace.Facet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tight points and facet maximality for the two mixing inequalities. -/

public section

open scoped BigOperators Matrix

namespace MixingInequality

variable {n : ℕ}

/-- The slice witness at any selected fractional part lies on the face
of the type-one mixing inequality. -/
lemma sliceWitness_mem_typeOne_face_of_mem
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    {i : Fin n} (hi : i ∈ s) :
    sliceWitness b (mixingFractionalPart b i) ∈
      face_set (mixingHull b) (mixingInequalityTypeOneCoeff b s) (mixingInequalityTypeOneRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      rcases hs with ⟨hfirst_pos, hindexChain, hfracChain⟩
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          have hfrac_nonneg : 0 ≤ mixingFractionalPart b i :=
            (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b i : ℚ) : ℝ))
          have hfrac_lt_one : mixingFractionalPart b i < 1 := by
            rw [mixingFractionalPart_eq_fract]
            exact Int.fract_lt_one (((b i : ℚ) : ℝ))
          have hwitnessHull :
              sliceWitness b (mixingFractionalPart b i) ∈ mixingHull b :=
            sliceWitness_mem_mixingHull b hfrac_nonneg hfrac_lt_one
          have hsum :
              mixingInequalityTypeOneSum b (first :: tail)
                  (sliceWitness b (mixingFractionalPart b i)) =
                mixingFractionalPart b last - mixingFractionalPart b i := by
            simpa [mixingInequalityTypeOneSum, hrev] using
              typeOneSumAux_slice_eq_last_sub_target b hfracChain hi
                (prev := 0) hfrac_nonneg
          rw [mem_typeOne_face_iff_of_reverse b first last tail revTail hrev]
          refine ⟨hwitnessHull, ?_⟩
          have hzero :
              sliceWitness b (mixingFractionalPart b i) 0 =
                mixingFractionalPart b i := by
            simp [sliceWitness]
          rw [hzero, hsum]
          ring

/-- The zero-level slice witness lies on the face of mixing inequality
the type-one inequality. -/
lemma sliceWitness_zero_mem_typeOne_face
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    sliceWitness b 0 ∈
      face_set (mixingHull b) (mixingInequalityTypeOneCoeff b s) (mixingInequalityTypeOneRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      rcases hs with ⟨hfirst_pos, hindexChain, hfracChain⟩
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          have hwitnessHull : sliceWitness b 0 ∈ mixingHull b :=
            sliceWitness_mem_mixingHull b (show 0 ≤ (0 : ℝ) by simp)
              (show (0 : ℝ) < 1 by norm_num)
          have hgt :
              ∀ j ∈ first :: tail, (0 : ℝ) < mixingFractionalPart b j := by
            have hsSeq : IsMixingIndexSequence b (first :: tail) := by
              exact ⟨hfirst_pos, hindexChain, hfracChain⟩
            intro j hj
            exact fract_pos_of_mem b hsSeq hj
          have hsum :
              mixingInequalityTypeOneSum b (first :: tail) (sliceWitness b 0) =
                mixingFractionalPart b last := by
            simpa [mixingInequalityTypeOneSum, hrev] using
              typeOneSumAux_slice_eq_last_sub_prev b
                (show 0 ≤ (0 : ℝ) by simp) (show (0 : ℝ) < 1 by norm_num)
                (prev := 0) (s := first :: tail) hgt hfracChain
          rw [mem_typeOne_face_iff_of_reverse b first last tail revTail hrev]
          refine ⟨hwitnessHull, ?_⟩
          simp [sliceWitness, hsum]

/-- The slice witness at any selected fractional part lies on the face
of the type-two mixing inequality. -/
lemma sliceWitness_mem_typeTwo_face_of_mem
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    {i : Fin n} (hi : i ∈ s) :
    sliceWitness b (mixingFractionalPart b i) ∈
      face_set (mixingHull b) (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      rcases hs with ⟨hfirst_pos, hindexChain, hfracChain⟩
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          have hfrac_nonneg : 0 ≤ mixingFractionalPart b i :=
            (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b i : ℚ) : ℝ))
          have hfrac_lt_one : mixingFractionalPart b i < 1 := by
            rw [mixingFractionalPart_eq_fract]
            exact Int.fract_lt_one (((b i : ℚ) : ℝ))
          have hwitnessHull :
              sliceWitness b (mixingFractionalPart b i) ∈ mixingHull b :=
            sliceWitness_mem_mixingHull b hfrac_nonneg hfrac_lt_one
          have hsum :
              mixingInequalityTypeOneSum b (first :: tail)
                  (sliceWitness b (mixingFractionalPart b i)) =
                mixingFractionalPart b last - mixingFractionalPart b i := by
            simpa [mixingInequalityTypeOneSum, hrev] using
              typeOneSumAux_slice_eq_last_sub_target b hfracChain hi
                (prev := 0) hfrac_nonneg
          have hfirst_le : mixingFractionalPart b first ≤ mixingFractionalPart b i := by
            rcases List.mem_cons.mp hi with rfl | hiTail
            · exact le_rfl
            · exact le_of_lt (hfracChain.rel_cons hiTail)
          have hfirst_shift :
              sliceWitness b (mixingFractionalPart b i) first.succ - (⌊b first⌋ : ℝ) = 0 :=
            sliceWitness_shiftProfile_of_le b hfrac_nonneg hfrac_lt_one hfirst_le
          rw [mem_typeTwo_face_iff_of_reverse b first last tail revTail hrev]
          refine ⟨hwitnessHull, ?_⟩
          have hzero :
              sliceWitness b (mixingFractionalPart b i) 0 =
                mixingFractionalPart b i := by
            simp [sliceWitness]
          rw [hzero, hsum, hfirst_shift]
          ring

/-- A successor ray outside the selected sequence leaves the shifted
type-one sum unchanged. -/
private lemma typeOneSum_add_nonselected_successorRay
    (b : Fin n → ℚ) (s : List (Fin n)) (x : Fin (n + 1) → ℝ) {i : Fin n}
    (hi : i ∉ s) :
    mixingInequalityTypeOneSum b s (x + exercise_3_29_ray i.succ) =
      mixingInequalityTypeOneSum b s x := by
  -- A nonselected successor ray changes none of the selected successor coordinates in the sum.
  have haux :
      ∀ prev : ℝ, ∀ t : List (Fin n), i ∉ t →
        mixingInequalityTypeOneSumAux b (x + exercise_3_29_ray i.succ) prev t =
          mixingInequalityTypeOneSumAux b x prev t := by
    intro prev t
    induction t generalizing prev with
    | nil =>
        intro hnot
        rfl
    | cons j js ih =>
        intro hnot
        have hij : i ≠ j := by
          intro hEq
          exact hnot (by simp [hEq])
        have hsucc_ne : i.succ ≠ j.succ := fun hEq ↦ hij (by simpa using hEq)
        have hsucc_ne' : j.succ ≠ i.succ := by
          intro hEq
          exact hsucc_ne hEq.symm
        have htail : i ∉ js := by
          intro hmem
          exact hnot (by simp [hmem])
        have hcoord :
            (x + exercise_3_29_ray i.succ) j.succ - (⌊b j⌋ : ℝ) =
              x j.succ - (⌊b j⌋ : ℝ) := by
          calc
              (x + exercise_3_29_ray i.succ) j.succ - (⌊b j⌋ : ℝ)
                  = (x j.succ + 0) - (⌊b j⌋ : ℝ) := by
                    simp [Pi.add_apply, exercise_3_29_ray_apply, hsucc_ne']
              _ = x j.succ - (⌊b j⌋ : ℝ) := by
                  ring
        rw [mixingInequalityTypeOneSumAux, mixingInequalityTypeOneSumAux, hcoord,
          ih _ htail]
  simpa [mixingInequalityTypeOneSum] using haux 0 s hi

/-- A successor ray outside the selected sequence stays inside the face
of the type-one mixing inequality. -/
lemma typeOneFace_add_nonselected_successorRay_mem
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    {x : Fin (n + 1) → ℝ} {i : Fin n}
    (hx : x ∈ face_set (mixingHull b) (mixingInequalityTypeOneCoeff b s) (mixingInequalityTypeOneRhs b s))
    (hi : i ∉ s) :
    x + exercise_3_29_ray i.succ ∈
      face_set (mixingHull b) (mixingInequalityTypeOneCoeff b s) (mixingInequalityTypeOneRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          rcases (mem_typeOne_face_iff_of_reverse b first last tail revTail hrev x).1 hx with
            ⟨hxHull, hxEq⟩
          rw [mem_typeOne_face_iff_of_reverse b first last tail revTail hrev]
          refine ⟨mixingHull_add_successorRay_mem b i hxHull, ?_⟩
          rw [typeOneSum_add_nonselected_successorRay b (first :: tail) x hi]
          have hzero :
              (x + exercise_3_29_ray i.succ) 0 = x 0 := by
            have hzero_ray : exercise_3_29_ray i.succ 0 = 0 := by
              have hsucc_ne_zero : (i.succ : Fin (n + 1)) ≠ 0 := by
                simp
              have hzero_ne_succ : (0 : Fin (n + 1)) ≠ i.succ := by
                intro hEq
                exact hsucc_ne_zero hEq.symm
              simp [exercise_3_29_ray_apply, hzero_ne_succ]
            simp [Pi.add_apply, hzero_ray]
          simpa [hzero] using hxEq

/-- A successor ray outside the selected sequence stays inside the face
of the type-two mixing inequality. -/
lemma typeTwoFace_add_nonselected_successorRay_mem
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    {x : Fin (n + 1) → ℝ} {i : Fin n}
    (hx : x ∈ face_set (mixingHull b) (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s))
    (hi : i ∉ s) :
    x + exercise_3_29_ray i.succ ∈
      face_set (mixingHull b) (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          rcases (mem_typeTwo_face_iff_of_reverse b first last tail revTail hrev x).1 hx with
            ⟨hxHull, hxEq⟩
          have hif : i ≠ first := by
            intro hEq
            exact hi (by simp [hEq])
          rw [mem_typeTwo_face_iff_of_reverse b first last tail revTail hrev]
          refine ⟨mixingHull_add_successorRay_mem b i hxHull, ?_⟩
          rw [typeOneSum_add_nonselected_successorRay b (first :: tail) x hi]
          have hzero :
              (x + exercise_3_29_ray i.succ) 0 = x 0 := by
            have hzero_ray : exercise_3_29_ray i.succ 0 = 0 := by
              have hsucc_ne_zero : (i.succ : Fin (n + 1)) ≠ 0 := by
                simp
              have hzero_ne_succ : (0 : Fin (n + 1)) ≠ i.succ := by
                intro hEq
                exact hsucc_ne_zero hEq.symm
              simp [exercise_3_29_ray_apply, hzero_ne_succ]
            simp [Pi.add_apply, hzero_ray]
          have hfirst :
              (x + exercise_3_29_ray i.succ) first.succ - (⌊b first⌋ : ℝ) =
                x first.succ - (⌊b first⌋ : ℝ) := by
            have hfirst_succ_ne : first.succ ≠ i.succ := by
              intro hEq
              exact hif (by simpa using hEq.symm)
            have hfirst_ray : exercise_3_29_ray i.succ first.succ = 0 := by
              simp [exercise_3_29_ray_apply, hfirst_succ_ne]
            simp [Pi.add_apply, hfirst_ray]
          rw [hzero, hfirst]
          exact hxEq

/-- Translating by the head ray stays inside the face of mixing
inequality the type-two inequality. -/
lemma typeTwoFace_add_headRay_mem
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    {x : Fin (n + 1) → ℝ}
    (hx : x ∈ face_set (mixingHull b) (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s)) :
    x + exercise_3_29_ray (0 : Fin (n + 1)) ∈
      face_set (mixingHull b) (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          rcases (mem_typeTwo_face_iff_of_reverse b first last tail revTail hrev x).1 hx with
            ⟨hxHull, hxEq⟩
          rw [mem_typeTwo_face_iff_of_reverse b first last tail revTail hrev]
          refine ⟨mixingHull_add_headRay_mem b hxHull, ?_⟩
          rw [typeOneSum_add_headRay b (first :: tail) x]
          rw [hrev]
          have hzero :
              (x + exercise_3_29_ray (0 : Fin (n + 1))) 0 = x 0 + 1 := by
            simp [exercise_3_29_ray_apply]
          have hfirst :
              (x + exercise_3_29_ray (0 : Fin (n + 1))) first.succ - (⌊b first⌋ : ℝ) =
                (x first.succ - (⌊b first⌋ : ℝ)) - 1 := by
            have hsucc_ne_zero : ¬ (first.succ : Fin (n + 1)) = 0 := by
              simp
            calc
              (x + exercise_3_29_ray (0 : Fin (n + 1))) first.succ - (⌊b first⌋ : ℝ)
                  = (x first.succ + (-1 : ℝ)) - (⌊b first⌋ : ℝ) := by
                      simp [Pi.add_apply, exercise_3_29_ray_apply, hsucc_ne_zero]
              _ = (x first.succ - (⌊b first⌋ : ℝ)) - 1 := by
                    ring
          rw [hzero, hfirst]
          ring_nf at hxEq ⊢
          linarith

/-- Shifting the zero slice by the head ray stays in `mixingHull b`
but leaves the type-one equality face. -/
private lemma sliceWitness_zero_add_headRay_not_mem_typeOne_face
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    sliceWitness b 0 + exercise_3_29_ray (0 : Fin (n + 1)) ∉
      face_set (mixingHull b) (mixingInequalityTypeOneCoeff b s) (mixingInequalityTypeOneRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      rcases hs with ⟨hfirst_pos, hindexChain, hfracChain⟩
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          have hzeroFace :
              sliceWitness b 0 ∈
                face_set
                  (mixingHull b)
                  (mixingInequalityTypeOneCoeff b (first :: tail))
                  (mixingInequalityTypeOneRhs b (first :: tail)) := by
            simpa using
              sliceWitness_zero_mem_typeOne_face b (first :: tail)
                ⟨hfirst_pos, hindexChain, hfracChain⟩
          rcases
              (mem_typeOne_face_iff_of_reverse b first last tail revTail hrev
                (sliceWitness b 0)).1 hzeroFace with
            ⟨hzeroHull, hzeroEq⟩
          have hsum_zero :
              mixingInequalityTypeOneSum b (first :: tail) (sliceWitness b 0) =
                mixingFractionalPart b last := by
            have hzero_coord : sliceWitness b 0 0 = 0 := by
              simp [sliceWitness]
            rw [hzero_coord] at hzeroEq
            simpa using hzeroEq.symm
          intro hmem
          rcases
              (mem_typeOne_face_iff_of_reverse b first last tail revTail hrev
                (sliceWitness b 0 + exercise_3_29_ray (0 : Fin (n + 1)))).1 hmem with
            ⟨-, hshiftEq⟩
          have hsum_shift :
              mixingInequalityTypeOneSum b (first :: tail)
                  (sliceWitness b 0 + exercise_3_29_ray (0 : Fin (n + 1))) =
                mixingInequalityTypeOneSum b (first :: tail) (sliceWitness b 0) -
                  mixingFractionalPart b last := by
            simpa [hrev, sub_eq_add_neg] using
              typeOneSum_add_headRay b (first :: tail) (sliceWitness b 0)
          have hshift_zero :
              (sliceWitness b 0 + exercise_3_29_ray (0 : Fin (n + 1))) 0 = 1 := by
            simp [sliceWitness, exercise_3_29_ray_apply]
          have hlast_lt_one : mixingFractionalPart b last < 1 := by
            rw [mixingFractionalPart_eq_fract]
            exact Int.fract_lt_one (((b last : ℚ) : ℝ))
          rw [hshift_zero, hsum_shift, hsum_zero] at hshiftEq
          linarith

/-- Any tail member of `first :: tail` occurs immediately after some
earlier selected index. -/
private lemma exists_adjacent_split_of_mem_tail
    {α : Type*} {first curr : α} {tail : List α} (hcurr : curr ∈ tail) :
    ∃ pre : List α, ∃ prev : α, ∃ suffix : List α,
      first :: tail = pre ++ prev :: curr :: suffix := by
  -- Recover the predecessor by walking down the tail until `curr` becomes the next entry.
  induction tail generalizing first with
  | nil =>
      cases hcurr
  | cons next tail ih =>
      rcases List.mem_cons.mp hcurr with rfl | hcurrTail
      · exact ⟨[], first, tail, by simp⟩
      · rcases ih (first := next) hcurrTail with ⟨pre, prev, suffix, hsplit⟩
        exact ⟨first :: pre, prev, suffix, by
          simpa [List.cons_append] using congrArg (List.cons first) hsplit⟩

/-- The successor-coordinate
part of the first selected witness difference has only the head selected contribution. -/
private lemma firstSliceStep_succSum_eq_of_offSupportZero
    (b : Fin n → ℚ) (first : Fin n) (tail : List (Fin n))
    (hs : IsMixingIndexSequence b (first :: tail))
    {d : Fin (n + 1) → ℝ}
    (hoff : ∀ i : Fin n, i ∉ first :: tail → d i.succ = 0) :
    ∑ i : Fin n,
        d i.succ * ((sliceWitness b (mixingFractionalPart b first) -
          sliceWitness b 0) i.succ) =
      -d first.succ := by
  rcases hs with ⟨hfirst_pos, _, hfracChain⟩
  have hfrac_nonneg : 0 ≤ mixingFractionalPart b first :=
    (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b first : ℚ) : ℝ))
  have hfrac_lt_one : mixingFractionalPart b first < 1 := by
    rw [mixingFractionalPart_eq_fract]
    exact Int.fract_lt_one (((b first : ℚ) : ℝ))
  -- Every successor contribution vanishes except the first selected coordinate.
  rw [Fintype.sum_eq_single first]
  · have hfirst_diff :
        (sliceWitness b (mixingFractionalPart b first) - sliceWitness b 0) first.succ =
          -1 := by
      have htarget_zero :
          sliceWitness b (mixingFractionalPart b first) first.succ - (⌊b first⌋ : ℝ) = 0 :=
        sliceWitness_shiftProfile_of_le b hfrac_nonneg hfrac_lt_one le_rfl
      have hzero_one : sliceWitness b 0 first.succ - (⌊b first⌋ : ℝ) = 1 :=
        sliceWitness_shiftProfile_of_lt b (show 0 ≤ (0 : ℝ) by simp)
          (show (0 : ℝ) < 1 by norm_num) hfirst_pos
      have htarget_coord :
          sliceWitness b (mixingFractionalPart b first) first.succ = (⌊b first⌋ : ℝ) := by
        linarith
      have hzero_coord : sliceWitness b 0 first.succ = (⌊b first⌋ : ℝ) + 1 := by
        linarith
      calc
        (sliceWitness b (mixingFractionalPart b first) - sliceWitness b 0) first.succ =
            sliceWitness b (mixingFractionalPart b first) first.succ -
              sliceWitness b 0 first.succ := by
                simp
        _ = (⌊b first⌋ : ℝ) - ((⌊b first⌋ : ℝ) + 1) := by
          rw [htarget_coord, hzero_coord]
        _ = -1 := by ring
    rw [hfirst_diff]
    ring
  · intro i hi
    by_cases hisel : i ∈ first :: tail
    · rcases List.mem_cons.mp hisel with rfl | hiTail
      · exact (hi rfl).elim
      · have hfirst_lt_i : mixingFractionalPart b first < mixingFractionalPart b i :=
          hfracChain.rel_cons hiTail
        have hi_pos : (0 : ℝ) < mixingFractionalPart b i := lt_trans hfirst_pos hfirst_lt_i
        have hdiff_zero :
            (sliceWitness b (mixingFractionalPart b first) - sliceWitness b 0) i.succ =
              0 := by
          have htarget_one :
              sliceWitness b (mixingFractionalPart b first) i.succ - (⌊b i⌋ : ℝ) = 1 :=
            sliceWitness_shiftProfile_of_lt b hfrac_nonneg hfrac_lt_one hfirst_lt_i
          have hzero_one : sliceWitness b 0 i.succ - (⌊b i⌋ : ℝ) = 1 :=
            sliceWitness_shiftProfile_of_lt b (show 0 ≤ (0 : ℝ) by simp)
              (show (0 : ℝ) < 1 by norm_num) hi_pos
          have htarget_coord :
              sliceWitness b (mixingFractionalPart b first) i.succ = (⌊b i⌋ : ℝ) + 1 := by
            linarith
          have hzero_coord : sliceWitness b 0 i.succ = (⌊b i⌋ : ℝ) + 1 := by
            linarith
          calc
            (sliceWitness b (mixingFractionalPart b first) - sliceWitness b 0) i.succ =
                sliceWitness b (mixingFractionalPart b first) i.succ -
                  sliceWitness b 0 i.succ := by
                    simp
            _ = ((⌊b i⌋ : ℝ) + 1) - ((⌊b i⌋ : ℝ) + 1) := by
              rw [htarget_coord, hzero_coord]
            _ = 0 := by ring
        rw [hdiff_zero]
        ring
    · rw [hoff i hisel]
      ring

/-- The first selected witness difference exposes the first selected
successor coordinate once off-support coordinates are known to vanish. -/
private lemma firstSliceStep_dot_eq_of_offSupportZero
    (b : Fin n → ℚ) (first : Fin n) (tail : List (Fin n))
    (hs : IsMixingIndexSequence b (first :: tail))
    {d : Fin (n + 1) → ℝ}
    (hoff : ∀ i : Fin n, i ∉ first :: tail → d i.succ = 0) :
    d ⬝ᵥ (sliceWitness b (mixingFractionalPart b first) - sliceWitness b 0) =
      mixingFractionalPart b first * d 0 - d first.succ := by
  have hhead :
      (sliceWitness b (mixingFractionalPart b first) - sliceWitness b 0) 0 =
        mixingFractionalPart b first := by
    -- The witness head coordinate is exactly the slice level.
    simp [sliceWitness]
  have hsum :
      ∑ i : Fin n,
          d i.succ * ((sliceWitness b (mixingFractionalPart b first) -
            sliceWitness b 0) i.succ) =
        -d first.succ := by
    exact firstSliceStep_succSum_eq_of_offSupportZero b first tail hs hoff
  -- Expand the dot product once, then combine the head coordinate with the single surviving tail
  -- term.
  rw [dotProduct, Fin.sum_univ_succ, hhead, hsum]
  ring

/-- The successor-coordinate
part of an adjacent selected witness difference has only the later selected contribution. -/
private lemma adjacentSliceStep_succSum_eq_of_offSupportZero
    (b : Fin n → ℚ) (pre : List (Fin n)) (prev curr : Fin n) (suffix : List (Fin n))
    (hs : IsMixingIndexSequence b (pre ++ prev :: curr :: suffix))
    {d : Fin (n + 1) → ℝ}
    (hoff : ∀ i : Fin n, i ∉ pre ++ prev :: curr :: suffix → d i.succ = 0) :
    ∑ i : Fin n,
        d i.succ * ((sliceWitness b (mixingFractionalPart b curr) -
          sliceWitness b (mixingFractionalPart b prev)) i.succ) =
      -d curr.succ := by
  have hfracChain :
      (pre ++ prev :: curr :: suffix).IsChain
        (fun i j ↦ mixingFractionalPart b i < mixingFractionalPart b j) := by
    cases pre with
    | nil =>
        rcases hs with ⟨_, _, hfracChain⟩
        exact hfracChain
    | cons i pre =>
        rcases hs with ⟨_, _, hfracChain⟩
        exact hfracChain
  have hprev_nonneg : 0 ≤ mixingFractionalPart b prev :=
    (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b prev : ℚ) : ℝ))
  have hcurr_nonneg : 0 ≤ mixingFractionalPart b curr :=
    (by simpa [mixingFractionalPart_eq_fract] using Int.fract_nonneg ((b curr : ℚ) : ℝ))
  have hprev_lt_one : mixingFractionalPart b prev < 1 := by
    rw [mixingFractionalPart_eq_fract]
    exact Int.fract_lt_one (((b prev : ℚ) : ℝ))
  have hcurr_lt_one : mixingFractionalPart b curr < 1 := by
    rw [mixingFractionalPart_eq_fract]
    exact Int.fract_lt_one (((b curr : ℚ) : ℝ))
  have hdropFracChain :
      ∀ {left right : List (Fin n)},
        (left ++ right).IsChain (fun i j ↦ mixingFractionalPart b i < mixingFractionalPart b j) →
          right.IsChain (fun i j ↦ mixingFractionalPart b i < mixingFractionalPart b j) := by
    intro left
    induction left with
    | nil =>
        intro right hchain
        simpa using hchain
    | cons i left ih =>
        intro right hchain
        simpa [List.cons_append] using ih hchain.tail
  have hprevCurrChain :
      (prev :: curr :: suffix).IsChain
        (fun i j ↦ mixingFractionalPart b i < mixingFractionalPart b j) := by
    simpa using
      hdropFracChain (left := pre) (right := prev :: curr :: suffix) hfracChain
  have hcurrSuffixChain :
      (curr :: suffix).IsChain (fun i j ↦ mixingFractionalPart b i < mixingFractionalPart b j) := by
    exact hprevCurrChain.tail
  have hprev_lt_curr : mixingFractionalPart b prev < mixingFractionalPart b curr := by
    simpa using hprevCurrChain.rel
  -- Only the later selected coordinate `curr.succ` survives in the successor sum.
  rw [Fintype.sum_eq_single curr]
  · have hcurr_diff :
        (sliceWitness b (mixingFractionalPart b curr) -
            sliceWitness b (mixingFractionalPart b prev)) curr.succ =
          -1 := by
      have htarget_zero :
          sliceWitness b (mixingFractionalPart b curr) curr.succ - (⌊b curr⌋ : ℝ) = 0 :=
        sliceWitness_shiftProfile_of_le b hcurr_nonneg hcurr_lt_one le_rfl
      have hprev_one :
          sliceWitness b (mixingFractionalPart b prev) curr.succ - (⌊b curr⌋ : ℝ) = 1 :=
        sliceWitness_shiftProfile_of_lt b hprev_nonneg hprev_lt_one hprev_lt_curr
      have htarget_coord :
          sliceWitness b (mixingFractionalPart b curr) curr.succ = (⌊b curr⌋ : ℝ) := by
        linarith
      have hprev_coord :
          sliceWitness b (mixingFractionalPart b prev) curr.succ = (⌊b curr⌋ : ℝ) + 1 := by
        linarith
      calc
        (sliceWitness b (mixingFractionalPart b curr) -
            sliceWitness b (mixingFractionalPart b prev)) curr.succ =
            sliceWitness b (mixingFractionalPart b curr) curr.succ -
              sliceWitness b (mixingFractionalPart b prev) curr.succ := by
                simp
        _ = (⌊b curr⌋ : ℝ) - ((⌊b curr⌋ : ℝ) + 1) := by
          rw [htarget_coord, hprev_coord]
        _ = -1 := by ring
    rw [hcurr_diff]
    ring
  · intro i hi
    by_cases hisel : i ∈ pre ++ prev :: curr :: suffix
    · have hdiff_zero :
          (sliceWitness b (mixingFractionalPart b curr) -
              sliceWitness b (mixingFractionalPart b prev)) i.succ =
            0 := by
        rw [List.mem_append] at hisel
        rcases hisel with hiPre | hiRest
        · rcases List.mem_iff_append.mp hiPre with ⟨left, right, hsplitPre⟩
          have hchainAtI :
              (i :: right ++ prev :: curr :: suffix).IsChain
                  (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) := by
            have hfull :
                (left ++ i :: right ++ prev :: curr :: suffix).IsChain
                    (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) := by
              simpa [hsplitPre, List.append_assoc] using hfracChain
            have hfull' :
                (left ++ (i :: right ++ prev :: curr :: suffix)).IsChain
                    (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k) := by
              simpa [List.append_assoc] using hfull
            exact hdropFracChain (left := left) (right := i :: right ++ prev :: curr :: suffix)
              hfull'
          have hi_le_prev : mixingFractionalPart b i ≤ mixingFractionalPart b prev := by
            simpa [List.append_assoc] using
              le_of_lt (hchainAtI.rel_cons (show prev ∈ right ++ prev :: curr :: suffix by simp))
          have hi_le_curr : mixingFractionalPart b i ≤ mixingFractionalPart b curr :=
            le_trans hi_le_prev (le_of_lt hprev_lt_curr)
          have hcurr_zero :
              sliceWitness b (mixingFractionalPart b curr) i.succ - (⌊b i⌋ : ℝ) = 0 :=
            sliceWitness_shiftProfile_of_le b hcurr_nonneg hcurr_lt_one hi_le_curr
          have hprev_zero :
              sliceWitness b (mixingFractionalPart b prev) i.succ - (⌊b i⌋ : ℝ) = 0 :=
            sliceWitness_shiftProfile_of_le b hprev_nonneg hprev_lt_one hi_le_prev
          have hcurr_coord :
              sliceWitness b (mixingFractionalPart b curr) i.succ = (⌊b i⌋ : ℝ) := by
            linarith
          have hprev_coord :
              sliceWitness b (mixingFractionalPart b prev) i.succ = (⌊b i⌋ : ℝ) := by
            linarith
          calc
            (sliceWitness b (mixingFractionalPart b curr) -
                sliceWitness b (mixingFractionalPart b prev)) i.succ =
                sliceWitness b (mixingFractionalPart b curr) i.succ -
                  sliceWitness b (mixingFractionalPart b prev) i.succ := by
                    simp
            _ = (⌊b i⌋ : ℝ) - (⌊b i⌋ : ℝ) := by
              rw [hcurr_coord, hprev_coord]
            _ = 0 := by ring
        · rcases List.mem_cons.mp hiRest with hEqPrev | hiRest
          · have hcurr_zero :
              sliceWitness b (mixingFractionalPart b curr) prev.succ - (⌊b prev⌋ : ℝ) = 0 :=
            sliceWitness_shiftProfile_of_le b hcurr_nonneg hcurr_lt_one (le_of_lt hprev_lt_curr)
            have hprev_zero :
                sliceWitness b (mixingFractionalPart b prev) prev.succ - (⌊b prev⌋ : ℝ) = 0 :=
              sliceWitness_shiftProfile_of_le b hprev_nonneg hprev_lt_one le_rfl
            have hcurr_coord :
                sliceWitness b (mixingFractionalPart b curr) prev.succ = (⌊b prev⌋ : ℝ) := by
              linarith
            have hprev_coord :
                sliceWitness b (mixingFractionalPart b prev) prev.succ = (⌊b prev⌋ : ℝ) := by
              linarith
            have hprev_diff_zero :
                (sliceWitness b (mixingFractionalPart b curr) -
                    sliceWitness b (mixingFractionalPart b prev)) prev.succ =
                  0 := by
              calc
                (sliceWitness b (mixingFractionalPart b curr) -
                    sliceWitness b (mixingFractionalPart b prev)) prev.succ =
                    sliceWitness b (mixingFractionalPart b curr) prev.succ -
                      sliceWitness b (mixingFractionalPart b prev) prev.succ := by
                        simp
                _ = (⌊b prev⌋ : ℝ) - (⌊b prev⌋ : ℝ) := by
                  rw [hcurr_coord, hprev_coord]
                _ = 0 := by ring
            simpa [hEqPrev] using hprev_diff_zero
          · rcases List.mem_cons.mp hiRest with hEqCurr | hiSuffix
            · exact (hi hEqCurr).elim
            · have hcurr_lt_i : mixingFractionalPart b curr < mixingFractionalPart b i := by
                simpa using hcurrSuffixChain.rel_cons hiSuffix
              have hprev_lt_i : mixingFractionalPart b prev < mixingFractionalPart b i :=
                lt_trans hprev_lt_curr hcurr_lt_i
              have hcurr_one :
                  sliceWitness b (mixingFractionalPart b curr) i.succ - (⌊b i⌋ : ℝ) = 1 :=
                sliceWitness_shiftProfile_of_lt b hcurr_nonneg hcurr_lt_one hcurr_lt_i
              have hprev_one :
                  sliceWitness b (mixingFractionalPart b prev) i.succ - (⌊b i⌋ : ℝ) = 1 :=
                sliceWitness_shiftProfile_of_lt b hprev_nonneg hprev_lt_one hprev_lt_i
              have hcurr_coord :
                  sliceWitness b (mixingFractionalPart b curr) i.succ = (⌊b i⌋ : ℝ) + 1 := by
                linarith
              have hprev_coord :
                  sliceWitness b (mixingFractionalPart b prev) i.succ = (⌊b i⌋ : ℝ) + 1 := by
                linarith
              calc
                (sliceWitness b (mixingFractionalPart b curr) -
                    sliceWitness b (mixingFractionalPart b prev)) i.succ =
                    sliceWitness b (mixingFractionalPart b curr) i.succ -
                      sliceWitness b (mixingFractionalPart b prev) i.succ := by
                        simp
                _ = ((⌊b i⌋ : ℝ) + 1) - ((⌊b i⌋ : ℝ) + 1) := by
                  rw [hcurr_coord, hprev_coord]
                _ = 0 := by ring
      rw [hdiff_zero]
      ring
    · rw [hoff i hisel]
      ring

/-- The difference of adjacent selected slice witnesses exposes the
later selected successor coordinate once off-support coordinates vanish. -/
private lemma adjacentSliceStep_dot_eq_of_offSupportZero
    (b : Fin n → ℚ) (pre : List (Fin n)) (prev curr : Fin n) (suffix : List (Fin n))
    (hs : IsMixingIndexSequence b (pre ++ prev :: curr :: suffix))
    {d : Fin (n + 1) → ℝ}
    (hoff : ∀ i : Fin n, i ∉ pre ++ prev :: curr :: suffix → d i.succ = 0) :
    d ⬝ᵥ (sliceWitness b (mixingFractionalPart b curr) -
      sliceWitness b (mixingFractionalPart b prev)) =
      (mixingFractionalPart b curr - mixingFractionalPart b prev) * d 0 - d curr.succ := by
  have hhead :
      (sliceWitness b (mixingFractionalPart b curr) -
          sliceWitness b (mixingFractionalPart b prev)) 0 =
        mixingFractionalPart b curr - mixingFractionalPart b prev := by
    -- The witness head coordinate tracks the slice level exactly.
    simp [sliceWitness]
  have hsum :
      ∑ i : Fin n,
          d i.succ * ((sliceWitness b (mixingFractionalPart b curr) -
            sliceWitness b (mixingFractionalPart b prev)) i.succ) =
        -d curr.succ := by
    exact
      adjacentSliceStep_succSum_eq_of_offSupportZero b pre prev curr suffix hs
        hoff
  -- Expand the dot product once and combine the head coordinate with the unique surviving
  -- `curr.succ` contribution.
  rw [dotProduct, Fin.sum_univ_succ, hhead, hsum]
  ring

/-- Any exposed face
containing the equality set of the type-one inequality has exposing functional proportional to the type-one
coefficient vector. -/
private lemma typeOneContainingFaceFunctional_eq_smulCoeff
    (b : Fin n → ℚ) (first : Fin n) (tail : List (Fin n))
    (hsSeq : IsMixingIndexSequence b (first :: tail))
    {d : Fin (n + 1) → ℝ} {β : ℝ}
    (hsubsetFace :
      face_set
          (mixingHull b)
          (mixingInequalityTypeOneCoeff b (first :: tail))
          (mixingInequalityTypeOneRhs b (first :: tail)) ⊆
        face_set (mixingHull b) d β) :
    d = (-d 0) • mixingInequalityTypeOneCoeff b (first :: tail) := by
  have hsData := hsSeq
  rcases hsData with ⟨hfirst_pos, hindexChain, hfracChain⟩
  have hxZeroFace :
      sliceWitness b 0 ∈
        face_set
          (mixingHull b)
          (mixingInequalityTypeOneCoeff b (first :: tail))
          (mixingInequalityTypeOneRhs b (first :: tail)) := by
    -- The zero slice witness is the anchor point for the type-one equality face.
    simpa using sliceWitness_zero_mem_typeOne_face b (first :: tail) hsSeq
  have hxZeroG : sliceWitness b 0 ∈ face_set (mixingHull b) d β := hsubsetFace hxZeroFace
  have hoff : ∀ i : Fin n, i ∉ first :: tail → d i.succ = 0 := by
    intro i hi
    have hxRayFace :
        sliceWitness b 0 + exercise_3_29_ray i.succ ∈
          face_set
            (mixingHull b)
            (mixingInequalityTypeOneCoeff b (first :: tail))
            (mixingInequalityTypeOneRhs b (first :: tail)) := by
      -- Nonselected successor rays stay inside the target equality face.
      simpa using
        typeOneFace_add_nonselected_successorRay_mem b (first :: tail) hsSeq
          hxZeroFace hi
    have hxRayG :
        sliceWitness b 0 + exercise_3_29_ray i.succ ∈ face_set (mixingHull b) d β :=
      hsubsetFace hxRayFace
    have hdot_zero : d ⬝ᵥ exercise_3_29_ray i.succ = 0 := by
      -- Subtract the two points of the exposed face to isolate the ray direction.
      simpa [sub_eq_add_neg, Pi.add_apply] using dotProduct_sub_eq_zero_of_mem_face_set hxRayG hxZeroG
    simpa [MixingRelaxation.dotProduct_ray_succ] using hdot_zero
  have haux_zero (s : List (Fin n)) (prev : ℝ) :
      mixingInequalityTypeOneCoeffAux b prev s 0 = 0 := by
    induction s generalizing prev with
    | nil => simp [mixingInequalityTypeOneCoeffAux]
    | cons k ks ih => simp [mixingInequalityTypeOneCoeffAux, Ne.symm (Fin.succ_ne_zero k), ih]
  funext j
  refine Fin.cases ?_ ?_ j
  · -- The zeroth coordinate is always the scalar multiple of `-1`.
    symm
    calc
      ((-d 0) • mixingInequalityTypeOneCoeff b (first :: tail)) 0 = (-d 0) * (-1 : ℝ) := by
        simp [mixingInequalityTypeOneCoeff, haux_zero, smul_eq_mul]
      _ = d 0 := by ring
  · intro i
    by_cases his : i ∈ first :: tail
    · rcases List.mem_cons.mp his with hiFirst | hiTail
      · subst i
        have hxFirstFace :
            sliceWitness b (mixingFractionalPart b first) ∈
              face_set
                (mixingHull b)
                (mixingInequalityTypeOneCoeff b (first :: tail))
                (mixingInequalityTypeOneRhs b (first :: tail)) := by
          -- The first selected breakpoint witness also lies on the type-one face.
          simpa using
            sliceWitness_mem_typeOne_face_of_mem b (first :: tail) hsSeq
              (by simp)
        have hxFirstG :
            sliceWitness b (mixingFractionalPart b first) ∈ face_set (mixingHull b) d β :=
          hsubsetFace hxFirstFace
        have hfirst_step : mixingFractionalPart b first * d 0 - d first.succ = 0 := by
          -- The first selected witness difference exposes the first successor coordinate.
          calc
            mixingFractionalPart b first * d 0 - d first.succ =
                d ⬝ᵥ
                  (sliceWitness b (mixingFractionalPart b first) - sliceWitness b 0) := by
                    symm
                    exact
                      firstSliceStep_dot_eq_of_offSupportZero b first tail hsSeq
                        hoff
            _ = 0 := by
              simpa using dotProduct_sub_eq_zero_of_mem_face_set hxFirstG hxZeroG
        have hdFirst : d first.succ = mixingFractionalPart b first * d 0 := by
          linarith
        have hcoeffFirst :
            mixingInequalityTypeOneCoeff b (first :: tail) first.succ =
              -mixingFractionalPart b first := by
          simpa using typeOneCoeff_apply_headSucc b first tail hsSeq
        calc
          d first.succ = mixingFractionalPart b first * d 0 := hdFirst
          _ = (-d 0) * (-mixingFractionalPart b first) := by ring
          _ = ((-d 0) • mixingInequalityTypeOneCoeff b (first :: tail)) first.succ := by
            simp [hcoeffFirst, smul_eq_mul]
      · have hsplit := exists_adjacent_split_of_mem_tail (first := first) (curr := i) hiTail
        rcases hsplit with ⟨pre, prev, suffix, hsplit⟩
        have hsAdj : IsMixingIndexSequence b (pre ++ prev :: i :: suffix) := by
          simpa [hsplit] using hsSeq
        have hindexAdj : (pre ++ prev :: i :: suffix).IsChain (· < ·) := by
          simpa [hsplit] using hindexChain
        have hxPrevFace :
            sliceWitness b (mixingFractionalPart b prev) ∈
              face_set
                (mixingHull b)
                (mixingInequalityTypeOneCoeff b (first :: tail))
                (mixingInequalityTypeOneRhs b (first :: tail)) := by
          -- Every selected breakpoint witness stays on the type-one face.
          simpa [hsplit] using
            sliceWitness_mem_typeOne_face_of_mem b (first :: tail) hsSeq
              (by simp [hsplit])
        have hxCurrFace :
            sliceWitness b (mixingFractionalPart b i) ∈
              face_set
                (mixingHull b)
                (mixingInequalityTypeOneCoeff b (first :: tail))
                (mixingInequalityTypeOneRhs b (first :: tail)) := by
          simpa using
            sliceWitness_mem_typeOne_face_of_mem b (first :: tail) hsSeq
              (List.mem_cons_of_mem _ hiTail)
        have hxPrevG :
            sliceWitness b (mixingFractionalPart b prev) ∈ face_set (mixingHull b) d β :=
          hsubsetFace hxPrevFace
        have hxCurrG :
            sliceWitness b (mixingFractionalPart b i) ∈ face_set (mixingHull b) d β :=
          hsubsetFace hxCurrFace
        have hadj_step :
            (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 - d i.succ = 0 := by
          -- Adjacent selected witnesses expose the next selected coefficient.
          calc
            (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 - d i.succ =
                d ⬝ᵥ
                  (sliceWitness b (mixingFractionalPart b i) -
                    sliceWitness b (mixingFractionalPart b prev)) := by
                    symm
                    simpa [hsplit] using
                      adjacentSliceStep_dot_eq_of_offSupportZero b pre prev i
                        suffix hsAdj (fun k hk ↦ hoff k (by simpa only [hsplit] using hk))
            _ = 0 := by
              simpa using dotProduct_sub_eq_zero_of_mem_face_set hxCurrG hxPrevG
        have hdCurr :
            d i.succ = (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 := by
          linarith
        have hcoeffCurr :
            mixingInequalityTypeOneCoeff b (first :: tail) i.succ =
              -(mixingFractionalPart b i - mixingFractionalPart b prev) := by
          calc
            mixingInequalityTypeOneCoeff b (first :: tail) i.succ =
                mixingInequalityTypeOneCoeffAux b 0 (first :: tail) i.succ := by
                  exact typeOneCoeff_apply_succ b (first :: tail) i
            _ = -(mixingFractionalPart b i - mixingFractionalPart b prev) := by
              simpa [hsplit] using
                typeOneCoeffAux_apply_succ_of_adjacent b 0 pre prev i suffix
                  hindexAdj
        calc
          d i.succ = (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 := hdCurr
          _ = (-d 0) * (-(mixingFractionalPart b i - mixingFractionalPart b prev)) := by ring
          _ = ((-d 0) • mixingInequalityTypeOneCoeff b (first :: tail)) i.succ := by
            simp [hcoeffCurr, smul_eq_mul]
    · have hdOff : d i.succ = 0 := hoff i his
      have hcoeffOff : mixingInequalityTypeOneCoeff b (first :: tail) i.succ = 0 := by
        rw [typeOneCoeff_apply_succ]
        exact typeOneCoeffAux_eq_zero_of_not_mem b his
      simp [hdOff, hcoeffOff, smul_eq_mul]

/-- A proper exposed face of the mixing hull containing the type-one equality section
of an admissible list equals that section. -/
lemma typeOne_face_eq_of_subset_proper_face
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    {G : Set (Fin (n + 1) → ℝ)}
    (hG : is_proper_face (mixingHull b) G)
    (hsubset :
      face_set
          (mixingHull b)
          (mixingInequalityTypeOneCoeff b s)
          (mixingInequalityTypeOneRhs b s) ⊆
        G) :
    G =
      face_set
        (mixingHull b)
        (mixingInequalityTypeOneCoeff b s)
        (mixingInequalityTypeOneRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      rcases hs with ⟨hfirst_pos, hindexChain, hfracChain⟩
      have hsSeq : IsMixingIndexSequence b (first :: tail) := by
        exact ⟨hfirst_pos, hindexChain, hfracChain⟩
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          rcases is_proper_face_iff.mp hG with ⟨hG_exposed, hG_nonempty, hG_ssubset⟩
          rcases isExposed_iff_eq_empty_or_eq_face_set.mp hG_exposed with hG_empty |
              ⟨d, β, _, hG_eq⟩
          · obtain ⟨x, hx⟩ := hG_nonempty
            simp [hG_empty] at hx
          · have hxZeroFace :
                sliceWitness b 0 ∈
                  face_set
                    (mixingHull b)
                    (mixingInequalityTypeOneCoeff b (first :: tail))
                    (mixingInequalityTypeOneRhs b (first :: tail)) := by
              -- The zero slice witness is the anchor point for the type-one equality face.
              simpa using
                sliceWitness_zero_mem_typeOne_face b (first :: tail) hsSeq
            have hxZeroG :
                sliceWitness b 0 ∈ face_set (mixingHull b) d β := by
              -- Push the anchor point through the containing-face hypothesis.
              simpa [hG_eq] using hsubset hxZeroFace
            have hsubsetFace :
                face_set
                    (mixingHull b)
                    (mixingInequalityTypeOneCoeff b (first :: tail))
                    (mixingInequalityTypeOneRhs b (first :: tail)) ⊆
                  face_set (mixingHull b) d β := by
              intro x hx
              simpa [hG_eq] using hsubset hx
            have hd_eq :
                d = (-d 0) • mixingInequalityTypeOneCoeff b (first :: tail) := by
              exact
                typeOneContainingFaceFunctional_eq_smulCoeff b first tail hsSeq
                  hsubsetFace
            have hlam_ne : -d 0 ≠ 0 := by
              intro hlam_zero
              have hd_zero : d = 0 := by
                simpa [hlam_zero] using hd_eq
              obtain ⟨x, hxGmem⟩ := hG_nonempty
              have hβ_zero : β = 0 := by
                -- Any point on the face forces the rhs to vanish once the exposing vector is zero.
                have hx : x ∈ face_set (mixingHull b) d β := hG_eq ▸ hxGmem
                simpa [hd_zero] using (mem_face_set_iff.mp hx).2.symm
              have hG_all :
                  G = mixingHull b := by
                -- The zero functional cuts out the whole polyhedron.
                rw [hG_eq]
                ext x
                rw [mem_face_set_iff]
                simp [hd_zero, hβ_zero]
              exact hG_ssubset.ne hG_all
            have hβ_eq :
                β =
                  (-d 0) * mixingInequalityTypeOneRhs b (first :: tail) := by
              -- Evaluate the normalized exposing functional at the anchor point.
              calc
                β = d ⬝ᵥ sliceWitness b 0 := ((mem_face_set_iff.mp hxZeroG).2).symm
                _ =
                    ((-d 0) • mixingInequalityTypeOneCoeff b (first :: tail)) ⬝ᵥ
                      sliceWitness b 0 :=
                        congrArg (fun c ↦ c ⬝ᵥ sliceWitness b 0) hd_eq
                _ =
                    (-d 0) *
                      (mixingInequalityTypeOneCoeff b (first :: tail) ⬝ᵥ
                        sliceWitness b 0) := by
                          simpa [smul_eq_mul] using
                            (smul_dotProduct (-d 0)
                              (mixingInequalityTypeOneCoeff b (first :: tail))
                              (sliceWitness b 0))
                _ = (-d 0) * mixingInequalityTypeOneRhs b (first :: tail) := by
                      rw [(mem_face_set_iff.mp hxZeroFace).2]
            -- Repackage `G` as the same nonzero scaling of the target face.
            calc
              G = face_set (mixingHull b) d β := hG_eq
              _ =
                  face_set
                    (mixingHull b)
                    ((-d 0) • mixingInequalityTypeOneCoeff b (first :: tail))
                    ((-d 0) * mixingInequalityTypeOneRhs b (first :: tail)) :=
                      congrArg₂ (face_set (mixingHull b)) hd_eq hβ_eq
              _ =
                  face_set
                    (mixingHull b)
                    (mixingInequalityTypeOneCoeff b (first :: tail))
                    (mixingInequalityTypeOneRhs b (first :: tail)) :=
                      face_set_smul_eq_of_ne_zero hlam_ne

/-- For a strictly increasing list of indices with strictly increasing positive fractional
parts, the type-one mixing inequality defines a facet of the mixing hull. -/
theorem typeOne_facet_defining
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    facet_defining_inequality
      (mixingHull b)
      (mixingInequalityTypeOneCoeff b s)
      (mixingInequalityTypeOneRhs b s) := by
  let P := mixingHull b
  let F :=
    face_set P (mixingInequalityTypeOneCoeff b s) (mixingInequalityTypeOneRhs b s)
  have hvalid :
      is_valid_inequality P (mixingInequalityTypeOneCoeff b s) (mixingInequalityTypeOneRhs b s) := by
    simpa [P] using typeOne_valid_on_mixingHull b s hs
  have hproper : is_proper_face P F := by
    rw [is_proper_face_iff]
    refine ⟨?_, ?_, ?_⟩
    · -- The equality set of a valid mixing inequality is exposed.
      simpa [P, F] using isExposed_face_set_of_valid_inequality hvalid
    · -- The zero slice witness is a tight point of the type-one face.
      exact ⟨sliceWitness b 0, by
        simpa [P, F] using sliceWitness_zero_mem_typeOne_face b s hs⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact (mem_face_set_iff.mp (by simpa [F] using hx)).1
      · intro hFP
        have houtsideHull :
            sliceWitness b 0 + exercise_3_29_ray (0 : Fin (n + 1)) ∈ P := by
          have hzeroHull : sliceWitness b 0 ∈ P := by
            exact (mem_face_set_iff.mp
              (sliceWitness_zero_mem_typeOne_face b s hs)).1
          exact mixingHull_add_headRay_mem b hzeroHull
        have houtsideFace :
            sliceWitness b 0 + exercise_3_29_ray (0 : Fin (n + 1)) ∈ F :=
          hFP houtsideHull
        exact
          sliceWitness_zero_add_headRay_not_mem_typeOne_face b s hs
            houtsideFace
  rw [facet_defining_inequality_iff, is_facet_iff]
  refine ⟨hvalid, hproper, ?_⟩
  intro G hG hsubset
  -- maximal-face lemma for containing proper faces.
  simpa [P, F] using typeOne_face_eq_of_subset_proper_face b s hs hG hsubset

/-- The zero-level slice witness satisfies the type-two inequality
strictly, so it does not lie on the equality face of the type-two inequality. -/
private lemma sliceWitness_zero_not_mem_typeTwo_face
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    sliceWitness b 0 ∉
      face_set (mixingHull b) (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      rcases hs with ⟨hfirst_pos, hindexChain, hfracChain⟩
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          intro hmem
          rcases (mem_typeTwo_face_iff_of_reverse b first last tail revTail hrev
            (sliceWitness b 0)).1 hmem with ⟨hwitnessHull, hEq⟩
          have hgt :
              ∀ j ∈ first :: tail, (0 : ℝ) < mixingFractionalPart b j := by
            have hsSeq : IsMixingIndexSequence b (first :: tail) := by
              exact ⟨hfirst_pos, hindexChain, hfracChain⟩
            intro j hj
            exact fract_pos_of_mem b hsSeq hj
          have hsum :
              mixingInequalityTypeOneSum b (first :: tail) (sliceWitness b 0) =
                mixingFractionalPart b last := by
            simpa [mixingInequalityTypeOneSum, hrev] using
              typeOneSumAux_slice_eq_last_sub_prev b
                (show 0 ≤ (0 : ℝ) by simp) (show (0 : ℝ) < 1 by norm_num)
                (prev := 0) (s := first :: tail) hgt hfracChain
          have hfirst_shift :
              sliceWitness b 0 first.succ - (⌊b first⌋ : ℝ) = 1 :=
            sliceWitness_shiftProfile_of_lt b (show 0 ≤ (0 : ℝ) by simp)
              (show (0 : ℝ) < 1 by norm_num) hfirst_pos
          have hlast_lt_one : mixingFractionalPart b last < 1 := by
            rw [mixingFractionalPart_eq_fract]
            exact Int.fract_lt_one (((b last : ℚ) : ℝ))
          have hceil_gap :
              (⌈b first⌉ : ℝ) - (⌊b first⌋ : ℝ) = 1 := by
            rw [ceil_eq_floor_add_one_of_mixingFractionalPart_pos b hfirst_pos]
            ring
          simp [sliceWitness, hsum] at hEq
          cases hEq with
          | inl hgap =>
              have hlast_eq_one : mixingFractionalPart b last = 1 := by
                rw [mixingFractionalPart_eq_fract]
                nlinarith [hgap]
              linarith
          | inr hfloor =>
              linarith

/-- Any exposed face
containing the equality set of the type-two inequality has exposing functional proportional to the type-two
coefficient vector. -/
private lemma typeTwoContainingFaceFunctional_eq_smulCoeff
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hsSeq : IsMixingIndexSequence b (first :: tail))
    (hrev : (first :: tail).reverse = last :: revTail)
    {d : Fin (n + 1) → ℝ} {β : ℝ}
    (hsubsetFace :
      face_set
          (mixingHull b)
          (mixingInequalityTypeTwoCoeff b (first :: tail))
          (mixingInequalityTypeTwoRhs b (first :: tail)) ⊆
        face_set (mixingHull b) d β) :
    d = (-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail) := by
  have hsData := hsSeq
  rcases hsData with ⟨hfirst_pos, hindexChain, hfracChain⟩
  have hxFirstFace :
      sliceWitness b (mixingFractionalPart b first) ∈
        face_set
          (mixingHull b)
          (mixingInequalityTypeTwoCoeff b (first :: tail))
          (mixingInequalityTypeTwoRhs b (first :: tail)) := by
    -- The first selected breakpoint witness is the natural anchor point for type two.
    simpa using
      sliceWitness_mem_typeTwo_face_of_mem b (first :: tail) hsSeq (by simp)
  have hxFirstG :
      sliceWitness b (mixingFractionalPart b first) ∈ face_set (mixingHull b) d β :=
    hsubsetFace hxFirstFace
  have hoff : ∀ i : Fin n, i ∉ first :: tail → d i.succ = 0 := by
    intro i hi
    have hxRayFace :
        sliceWitness b (mixingFractionalPart b first) + exercise_3_29_ray i.succ ∈
          face_set
            (mixingHull b)
            (mixingInequalityTypeTwoCoeff b (first :: tail))
            (mixingInequalityTypeTwoRhs b (first :: tail)) := by
      -- Nonselected successor rays preserve the type-two equality face.
      simpa using
        typeTwoFace_add_nonselected_successorRay_mem b (first :: tail) hsSeq
          hxFirstFace hi
    have hxRayG :
        sliceWitness b (mixingFractionalPart b first) + exercise_3_29_ray i.succ ∈
          face_set (mixingHull b) d β := hsubsetFace hxRayFace
    have hdot_zero : d ⬝ᵥ exercise_3_29_ray i.succ = 0 := by
      -- Subtract the two points of the exposed face to isolate the ray direction.
      simpa [sub_eq_add_neg, Pi.add_apply] using dotProduct_sub_eq_zero_of_mem_face_set hxRayG hxFirstG
    simpa [MixingRelaxation.dotProduct_ray_succ] using hdot_zero
  have hheadRayG :
      sliceWitness b (mixingFractionalPart b first) + exercise_3_29_ray (0 : Fin (n + 1)) ∈
        face_set (mixingHull b) d β := by
    have hxHeadFace :
        sliceWitness b (mixingFractionalPart b first) +
            exercise_3_29_ray (0 : Fin (n + 1)) ∈
          face_set
            (mixingHull b)
            (mixingInequalityTypeTwoCoeff b (first :: tail))
            (mixingInequalityTypeTwoRhs b (first :: tail)) := by
      -- The head ray is the extra face-stability direction for the type-two inequality.
      simpa using typeTwoFace_add_headRay_mem b (first :: tail) hsSeq hxFirstFace
    exact hsubsetFace hxHeadFace
  have hd_ray_zero : d ⬝ᵥ exercise_3_29_ray (0 : Fin (n + 1)) = 0 := by
    -- The containing exposed face has zero variation along the head ray as well.
    simpa [sub_eq_add_neg, Pi.add_apply] using dotProduct_sub_eq_zero_of_mem_face_set hheadRayG hxFirstG
  have hc_ray_zero :
      mixingInequalityTypeTwoCoeff b (first :: tail) ⬝ᵥ exercise_3_29_ray (0 : Fin (n + 1)) = 0 := by
    have hxHeadFace :
        sliceWitness b (mixingFractionalPart b first) +
            exercise_3_29_ray (0 : Fin (n + 1)) ∈
          face_set
            (mixingHull b)
            (mixingInequalityTypeTwoCoeff b (first :: tail))
            (mixingInequalityTypeTwoRhs b (first :: tail)) := by
      simpa using typeTwoFace_add_headRay_mem b (first :: tail) hsSeq hxFirstFace
    -- The target face itself has the same head-ray invariance.
    simpa [sub_eq_add_neg, Pi.add_apply] using dotProduct_sub_eq_zero_of_mem_face_set hxHeadFace hxFirstFace
  have hsucc_eq_of_ne_first :
      ∀ {i : Fin n},
        i ≠ first →
          d i.succ = ((-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) i.succ := by
    intro i hiFirst
    by_cases hiTail : i ∈ tail
    · rcases exists_adjacent_split_of_mem_tail (first := first) (curr := i) hiTail with
          ⟨pre, prev, suffix, hsplit⟩
      have hsAdj : IsMixingIndexSequence b (pre ++ prev :: i :: suffix) := by
        simpa [hsplit] using hsSeq
      have hxPrevFace :
          sliceWitness b (mixingFractionalPart b prev) ∈
            face_set
              (mixingHull b)
              (mixingInequalityTypeTwoCoeff b (first :: tail))
              (mixingInequalityTypeTwoRhs b (first :: tail)) := by
        -- Selected breakpoint witnesses remain on the type-two face.
        simpa [hsplit] using
          sliceWitness_mem_typeTwo_face_of_mem b (first :: tail) hsSeq
            (by simp [hsplit])
      have hxCurrFace :
          sliceWitness b (mixingFractionalPart b i) ∈
            face_set
              (mixingHull b)
              (mixingInequalityTypeTwoCoeff b (first :: tail))
              (mixingInequalityTypeTwoRhs b (first :: tail)) := by
        simpa using
          sliceWitness_mem_typeTwo_face_of_mem b (first :: tail) hsSeq
            (List.mem_cons_of_mem _ hiTail)
      have hxPrevG :
          sliceWitness b (mixingFractionalPart b prev) ∈ face_set (mixingHull b) d β :=
        hsubsetFace hxPrevFace
      have hxCurrG :
          sliceWitness b (mixingFractionalPart b i) ∈ face_set (mixingHull b) d β :=
        hsubsetFace hxCurrFace
      have hadj_step :
          (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 - d i.succ = 0 := by
        -- Adjacent selected witnesses again isolate the later successor coordinate.
        calc
          (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 - d i.succ =
              d ⬝ᵥ
                (sliceWitness b (mixingFractionalPart b i) -
                  sliceWitness b (mixingFractionalPart b prev)) := by
                  symm
                  simpa [hsplit] using
                    adjacentSliceStep_dot_eq_of_offSupportZero b pre prev i
                      suffix hsAdj (fun k hk ↦ hoff k (by simpa only [hsplit] using hk))
          _ = 0 := by
            simpa using dotProduct_sub_eq_zero_of_mem_face_set hxCurrG hxPrevG
      have hdCurr : d i.succ = (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 := by
        linarith
      have hcoeffCurr :
          mixingInequalityTypeTwoCoeff b (first :: tail) i.succ =
            -(mixingFractionalPart b i - mixingFractionalPart b prev) := by
        calc
          mixingInequalityTypeTwoCoeff b (first :: tail) i.succ =
              mixingInequalityTypeOneCoeff b (first :: tail) i.succ := by
                exact
                  typeTwoCoeff_apply_succ_of_mem_tail b first last tail revTail
                    hrev hindexChain hiTail
          _ = -(mixingFractionalPart b i - mixingFractionalPart b prev) := by
            calc
              mixingInequalityTypeOneCoeff b (first :: tail) i.succ =
                  mixingInequalityTypeOneCoeffAux b 0 (first :: tail) i.succ := by
                    exact typeOneCoeff_apply_succ b (first :: tail) i
              _ = -(mixingFractionalPart b i - mixingFractionalPart b prev) := by
                have hindexAdj : (pre ++ prev :: i :: suffix).IsChain (· < ·) := by
                  simpa [hsplit] using hindexChain
                simpa [hsplit] using
                  typeOneCoeffAux_apply_succ_of_adjacent b 0 pre prev i suffix
                    hindexAdj
      calc
        d i.succ = (mixingFractionalPart b i - mixingFractionalPart b prev) * d 0 := hdCurr
        _ = (-d 0) * (-(mixingFractionalPart b i - mixingFractionalPart b prev)) := by ring
        _ = ((-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) i.succ := by
          simp [hcoeffCurr, smul_eq_mul]
    · have his : i ∉ first :: tail := by
        intro his'
        rcases List.mem_cons.mp his' with hEq | hmem
        · exact hiFirst hEq
        · exact hiTail hmem
      have hdOff : d i.succ = 0 := hoff i his
      have hcoeffOff : mixingInequalityTypeTwoCoeff b (first :: tail) i.succ = 0 := by
        have htypeOneOff :
            mixingInequalityTypeOneCoeff b (first :: tail) i.succ = 0 := by
          rw [typeOneCoeff_apply_succ]
          exact typeOneCoeffAux_eq_zero_of_not_mem b his
        simp [mixingInequalityTypeTwoCoeff, hrev, hiFirst, htypeOneOff]
      simp [hdOff, hcoeffOff, smul_eq_mul]
  have haux_zero (s : List (Fin n)) (prev : ℝ) :
      mixingInequalityTypeOneCoeffAux b prev s 0 = 0 := by
    induction s generalizing prev with
    | nil => simp [mixingInequalityTypeOneCoeffAux]
    | cons k ks ih => simp [mixingInequalityTypeOneCoeffAux, Ne.symm (Fin.succ_ne_zero k), ih]
  funext j
  refine Fin.cases ?_ ?_ j
  · symm
    calc
      ((-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) 0 = (-d 0) * (-1 : ℝ) := by
        simp [mixingInequalityTypeTwoCoeff, hrev, mixingInequalityTypeOneCoeff, haux_zero,
          Ne.symm (Fin.succ_ne_zero first), smul_eq_mul]
      _ = d 0 := by ring
  · intro i
    by_cases hiFirst : i = first
    · subst i
      have hscaled_ray_zero :
          ((-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) ⬝ᵥ
              exercise_3_29_ray (0 : Fin (n + 1)) = 0 := by
        -- Scaling preserves the head-ray vanishing of the target coefficient vector.
        calc
          ((-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) ⬝ᵥ
              exercise_3_29_ray (0 : Fin (n + 1)) =
              (-d 0) *
                (mixingInequalityTypeTwoCoeff b (first :: tail) ⬝ᵥ
                  exercise_3_29_ray (0 : Fin (n + 1))) := by
                    simpa [smul_eq_mul] using
                      (smul_dotProduct (-d 0)
                        (mixingInequalityTypeTwoCoeff b (first :: tail))
                        (exercise_3_29_ray (0 : Fin (n + 1))))
          _ = 0 := by rw [hc_ray_zero, mul_zero]
      have hsum_rest :
          ∑ k : Fin n,
              (d - (-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) k.succ =
            (d - (-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) first.succ := by
        apply Fintype.sum_eq_single first
        intro k hk
        simpa only [Pi.sub_apply, sub_eq_zero] using hsucc_eq_of_ne_first hk
      have hfirst_zero :
          (d - (-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) first.succ = 0 := by
        have hdiff_ray_zero :
            (d - (-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) ⬝ᵥ
                exercise_3_29_ray (0 : Fin (n + 1)) = 0 := by
          rw [sub_dotProduct, hd_ray_zero, hscaled_ray_zero]
          ring
        have hhead_zero :
            (d - (-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) 0 = 0 := by
          simp [mixingInequalityTypeTwoCoeff, hrev, mixingInequalityTypeOneCoeff, haux_zero,
            Ne.symm (Fin.succ_ne_zero first), smul_eq_mul]
        rw [MixingRelaxation.dotProduct_ray_zero, hsum_rest, hhead_zero] at hdiff_ray_zero
        linarith
      exact sub_eq_zero.mp (by simpa only [Pi.sub_apply] using hfirst_zero)
    · exact hsucc_eq_of_ne_first hiFirst

/-- A proper exposed face of the mixing hull containing the type-two equality section
of an admissible list equals that section. -/
lemma typeTwo_face_eq_of_subset_proper_face
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    {G : Set (Fin (n + 1) → ℝ)}
    (hG : is_proper_face (mixingHull b) G)
    (hsubset :
      face_set
          (mixingHull b)
          (mixingInequalityTypeTwoCoeff b s)
          (mixingInequalityTypeTwoRhs b s) ⊆
        G) :
    G =
      face_set
        (mixingHull b)
        (mixingInequalityTypeTwoCoeff b s)
        (mixingInequalityTypeTwoRhs b s) := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      rcases hs with ⟨hfirst_pos, hindexChain, hfracChain⟩
      have hsSeq : IsMixingIndexSequence b (first :: tail) := by
        exact ⟨hfirst_pos, hindexChain, hfracChain⟩
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          rcases is_proper_face_iff.mp hG with ⟨hG_exposed, hG_nonempty, hG_ssubset⟩
          rcases isExposed_iff_eq_empty_or_eq_face_set.mp hG_exposed with hG_empty |
              ⟨d, β, _, hG_eq⟩
          · obtain ⟨x, hx⟩ := hG_nonempty
            simp [hG_empty] at hx
          · have hxFirstFace :
                sliceWitness b (mixingFractionalPart b first) ∈
                  face_set
                    (mixingHull b)
                    (mixingInequalityTypeTwoCoeff b (first :: tail))
                    (mixingInequalityTypeTwoRhs b (first :: tail)) := by
              -- The first selected breakpoint witness is the natural anchor point for type two.
              simpa using
                sliceWitness_mem_typeTwo_face_of_mem b (first :: tail)
                  hsSeq (by simp)
            have hxFirstG :
                sliceWitness b (mixingFractionalPart b first) ∈
                  face_set (mixingHull b) d β := by
              -- Push the anchor point through the containing-face hypothesis.
              simpa [hG_eq] using hsubset hxFirstFace
            have hsubsetFace :
                face_set
                    (mixingHull b)
                    (mixingInequalityTypeTwoCoeff b (first :: tail))
                    (mixingInequalityTypeTwoRhs b (first :: tail)) ⊆
                  face_set (mixingHull b) d β := by
              intro x hx
              simpa [hG_eq] using hsubset hx
            have hd_eq :
                d = (-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail) := by
              exact
                typeTwoContainingFaceFunctional_eq_smulCoeff b first last tail revTail hsSeq hrev
                  hsubsetFace
            have hlam_ne : -d 0 ≠ 0 := by
              intro hlam_zero
              have hd_zero : d = 0 := by
                simpa [hlam_zero] using hd_eq
              obtain ⟨x, hxGmem⟩ := hG_nonempty
              have hβ_zero : β = 0 := by
                -- Any point on the face forces the rhs to vanish once the exposing vector is zero.
                have hx : x ∈ face_set (mixingHull b) d β := hG_eq ▸ hxGmem
                simpa [hd_zero] using (mem_face_set_iff.mp hx).2.symm
              have hG_all :
                  G = mixingHull b := by
                -- The zero functional cuts out the whole polyhedron.
                rw [hG_eq]
                ext x
                rw [mem_face_set_iff]
                simp [hd_zero, hβ_zero]
              exact hG_ssubset.ne hG_all
            have hβ_eq :
                β =
                  (-d 0) * mixingInequalityTypeTwoRhs b (first :: tail) := by
              -- Evaluate the normalized exposing functional at the type-two anchor point.
              calc
                β = d ⬝ᵥ sliceWitness b (mixingFractionalPart b first) :=
                    ((mem_face_set_iff.mp hxFirstG).2).symm
                _ =
                    ((-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail)) ⬝ᵥ
                      sliceWitness b (mixingFractionalPart b first) :=
                        congrArg (fun c ↦ c ⬝ᵥ sliceWitness b (mixingFractionalPart b first)) hd_eq
                _ =
                    (-d 0) *
                      (mixingInequalityTypeTwoCoeff b (first :: tail) ⬝ᵥ
                        sliceWitness b (mixingFractionalPart b first)) := by
                          simpa [smul_eq_mul] using
                            (smul_dotProduct (-d 0)
                              (mixingInequalityTypeTwoCoeff b (first :: tail))
                              (sliceWitness b (mixingFractionalPart b first)))
                _ = (-d 0) * mixingInequalityTypeTwoRhs b (first :: tail) := by
                      rw [(mem_face_set_iff.mp hxFirstFace).2]
            -- Repackage `G` as the same nonzero scaling of the target face.
            calc
              G = face_set (mixingHull b) d β := hG_eq
              _ =
                  face_set
                    (mixingHull b)
                    ((-d 0) • mixingInequalityTypeTwoCoeff b (first :: tail))
                    ((-d 0) * mixingInequalityTypeTwoRhs b (first :: tail)) :=
                      congrArg₂ (face_set (mixingHull b)) hd_eq hβ_eq
              _ =
                  face_set
                    (mixingHull b)
                    (mixingInequalityTypeTwoCoeff b (first :: tail))
                    (mixingInequalityTypeTwoRhs b (first :: tail)) :=
                      face_set_smul_eq_of_ne_zero hlam_ne

/-- For a strictly increasing list of indices with strictly increasing positive fractional
parts, the type-two mixing inequality defines a facet of the mixing hull. -/
theorem typeTwo_facet_defining
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s) :
    facet_defining_inequality
      (mixingHull b)
      (mixingInequalityTypeTwoCoeff b s)
      (mixingInequalityTypeTwoRhs b s) := by
  let P := mixingHull b
  let F :=
    face_set P (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s)
  have hvalid :
      is_valid_inequality P (mixingInequalityTypeTwoCoeff b s) (mixingInequalityTypeTwoRhs b s) := by
    simpa [P] using typeTwo_valid_on_mixingHull b s hs
  have hproper : is_proper_face P F := by
    rw [is_proper_face_iff]
    refine ⟨?_, ?_, ?_⟩
    · -- The equality set of a valid mixing inequality is exposed.
      simpa [P, F] using isExposed_face_set_of_valid_inequality hvalid
    · -- The first selected slice witness is tight for the type-two inequality.
      cases s with
      | nil =>
          cases hs
      | cons first tail =>
          exact ⟨sliceWitness b (mixingFractionalPart b first), by
            simpa [P, F] using
              sliceWitness_mem_typeTwo_face_of_mem b (first :: tail) hs
                (by simp)⟩
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact (mem_face_set_iff.mp (by simpa [F] using hx)).1
      · intro hFP
        have hzeroHull : sliceWitness b 0 ∈ P := by
          exact sliceWitness_mem_mixingHull b (show 0 ≤ (0 : ℝ) by simp)
            (show (0 : ℝ) < 1 by norm_num)
        have hzeroFace : sliceWitness b 0 ∈ F := hFP hzeroHull
        exact sliceWitness_zero_not_mem_typeTwo_face b s hs hzeroFace
  rw [facet_defining_inequality_iff, is_facet_iff]
  refine ⟨hvalid, hproper, ?_⟩
  intro G hG hsubset
  -- maximal-face lemma for containing proper faces.
  simpa [P, F] using typeTwo_face_eq_of_subset_proper_face b s hs hG hsubset

end MixingInequality
