/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.MixingSet
public import ReasLib.Optimization.Constraints.ExposedFace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Linear forms for the two mixing inequalities in head-tail coordinates. -/

public section

noncomputable section

variable {n : ℕ}

/-- Sums the selected successor coordinates weighted by successive fractional-part
increments of the rational data `b`. The first increment uses the supplied previous value. -/
@[expose] def mixingInequalityTypeOneRawSumAux
    (b : Fin n → ℚ) (x : Fin (n + 1) → ℝ) : ℝ → List (Fin n) → ℝ
  | _, [] => 0
  | prev, i :: is =>
      let fi := mixingFractionalPart b i
      (fi - prev) * x i.succ + mixingInequalityTypeOneRawSumAux b x fi is

/-- Sums the floors of the selected entries of `b`, weighted by successive fractional-part
increments starting from the supplied previous value. This is the floor contribution subtracted
from the raw selected-coordinate sum. -/
@[expose] def mixingInequalityFloorSumAux
    (b : Fin n → ℚ) : ℝ → List (Fin n) → ℝ
  | _, [] => 0
  | prev, i :: is =>
      let fi := mixingFractionalPart b i
      (fi - prev) * (⌊b i⌋ : ℝ) + mixingInequalityFloorSumAux b fi is

/-- Sums the selected successor coordinates of `x` after subtracting the corresponding
floors of `b`, with weights given by successive fractional-part increments starting from
the supplied previous value. -/
@[expose] def mixingInequalityTypeOneSumAux
    (b : Fin n → ℚ) (x : Fin (n + 1) → ℝ) : ℝ → List (Fin n) → ℝ
  | _, [] => 0
  | prev, i :: is =>
      let fi := mixingFractionalPart b i
      (fi - prev) * (x i.succ - (⌊b i⌋ : ℝ)) + mixingInequalityTypeOneSumAux b x fi is

/-- The left-hand-side increment sum for the first mixing inequality, using floor-shifted
successor coordinates and initial fractional part zero. -/
@[expose] def mixingInequalityTypeOneSum
    (b : Fin n → ℚ) (s : List (Fin n)) (x : Fin (n + 1) → ℝ) : ℝ :=
  mixingInequalityTypeOneSumAux b x 0 s

/-- The accumulated floor contribution for the shifted mixing inequalities, using
fractional-part increments with initial value zero. -/
@[expose] def mixingInequalityFloorSum
    (b : Fin n → ℚ) (s : List (Fin n)) : ℝ :=
  mixingInequalityFloorSumAux b 0 s

/-- The selected-coordinate contribution to the first mixing inequality's coefficient vector.
Each list entry adds the negative fractional-part increment at its successor coordinate,
starting from the supplied previous value. -/
@[expose] def mixingInequalityTypeOneCoeffAux
    (b : Fin n → ℚ) : ℝ → List (Fin n) → Fin (n + 1) → ℝ
  | _, [] => fun _ ↦ 0
  | prev, i :: is =>
      fun j ↦
        (if j = i.succ then -(mixingFractionalPart b i - prev) else 0) +
          mixingInequalityTypeOneCoeffAux b (mixingFractionalPart b i) is j

/-- The coefficient vector of the first mixing inequality, with coefficient `-1` at
coordinate zero and negative fractional-part increments at the selected successor coordinates. -/
@[expose] def mixingInequalityTypeOneCoeff
    (b : Fin n → ℚ) (s : List (Fin n)) : Fin (n + 1) → ℝ :=
  fun j ↦ (if j = 0 then (-1 : ℝ) else 0) + mixingInequalityTypeOneCoeffAux b 0 s j

/-- The right-hand side of the first mixing inequality in unshifted coordinates.
For a nonempty list it is the negative last fractional part minus the accumulated floor
contribution. For the empty list it is zero. -/
@[expose] def mixingInequalityTypeOneRhs
    (b : Fin n → ℚ) (s : List (Fin n)) : ℝ :=
  match s.reverse with
  | [] => 0
  | last :: _ => -mixingFractionalPart b last - mixingInequalityFloorSum b s

/-- The coefficient vector of the second mixing inequality. For a nonempty list it
subtracts one minus the last fractional part at the first selected successor coordinate
of the first inequality's vector. For the empty list it uses the first inequality's vector. -/
@[expose] def mixingInequalityTypeTwoCoeff
    (b : Fin n → ℚ) (s : List (Fin n)) : Fin (n + 1) → ℝ :=
  match s, s.reverse with
  | first :: _, last :: _ =>
      fun j ↦
        mixingInequalityTypeOneCoeff b s j +
          (if j = first.succ then -(1 - mixingFractionalPart b last) else 0)
  | _, _ => mixingInequalityTypeOneCoeff b s

/-- The right-hand side of the second mixing inequality in unshifted coordinates.
For a nonempty list it subtracts from the first right-hand side the floor of the first
selected entry multiplied by one minus the last fractional part. For the empty list it is zero. -/
@[expose] def mixingInequalityTypeTwoRhs
    (b : Fin n → ℚ) (s : List (Fin n)) : ℝ :=
  match s, s.reverse with
  | first :: _, last :: _ =>
      -mixingFractionalPart b last - mixingInequalityFloorSum b s -
        (1 - mixingFractionalPart b last) * (⌊b first⌋ : ℝ)
  | _, _ => 0

open scoped BigOperators Matrix

namespace MixingInequality

/-- An admissible mixing index list is nonempty and strictly increasing, with strictly
increasing fractional parts starting at a positive value. -/
@[expose] def IsMixingIndexSequence (b : Fin n → ℚ) : List (Fin n) → Prop
  | [] => False
  | i :: is =>
      0 < mixingFractionalPart b i ∧
        (i :: is).IsChain (· < ·) ∧
        (i :: is).IsChain (fun j k ↦ mixingFractionalPart b j < mixingFractionalPart b k)

/-- The shifted type-one mixing inequality bounds the last fractional part by the head
coordinate plus the weighted sum of the selected floor-shifted coordinates. -/
@[expose] def typeOne
    (b : Fin n → ℚ) (s : List (Fin n)) (x : Fin (n + 1) → ℝ) : Prop :=
  match s.reverse with
  | [] => True
  | last :: _ =>
      mixingFractionalPart b last ≤ x 0 + mixingInequalityTypeOneSum b s x

/-- The shifted type-two mixing inequality augments the type-one bound by the first
selected floor-shifted coordinate weighted by one minus the last fractional part. -/
@[expose] def typeTwo
    (b : Fin n → ℚ) (s : List (Fin n)) (x : Fin (n + 1) → ℝ) : Prop :=
  match s, s.reverse with
  | first :: _, last :: _ =>
      mixingFractionalPart b last ≤
        x 0 + mixingInequalityTypeOneSum b s x +
          (1 - mixingFractionalPart b last) * (x first.succ - (⌊b first⌋ : ℝ))
  | _, _ => True

/-- A zero-start mixing sequence
consists of a zero-fraction index followed by a nonempty admissible positive-fraction tail. -/
@[expose] def IsZeroStartMixingIndexSequence
    (b : Fin n → ℚ) (i : Fin n) : List (Fin n) → Prop
  | [] => False
  | j :: js =>
      mixingFractionalPart b i = 0 ∧ i < j ∧ IsMixingIndexSequence b (j :: js)

/-- The shifted type-two mixing inequality with a distinguished zero-fraction start
uses that index for the first-coordinate correction and the tail for the weighted sum. -/
@[expose] def typeTwoZeroStart
    (b : Fin n → ℚ) (i : Fin n) (s : List (Fin n)) (x : Fin (n + 1) → ℝ) : Prop :=
  match s.reverse with
  | [] => True
  | last :: _ =>
      mixingFractionalPart b last ≤
        x 0 + mixingInequalityTypeOneSum b s x +
          (1 - mixingFractionalPart b last) * (x i.succ - (⌊b i⌋ : ℝ))

/-- The region given by a nonnegative head, the covering inequalities at integral
entries, and the zero-start and positive-start mixing inequalities. -/
@[expose] def region
    (b : Fin n → ℚ) : Set (Fin (n + 1) → ℝ) :=
  {x | 0 ≤ x 0 ∧
      (((∀ i : Fin n, mixingFractionalPart b i = 0 → (b i : ℝ) ≤ x 0 + x i.succ) ∧
        ∀ i : Fin n, ∀ s : List (Fin n),
          IsZeroStartMixingIndexSequence b i s →
            typeTwoZeroStart b i s x) ∧
      ∀ s : List (Fin n), IsMixingIndexSequence b s →
        typeOne b s x ∧ typeTwo b s x)}

/-- Every member of an admissible sequence has positive fractional part. -/
lemma fract_pos_of_mem
    (b : Fin n → ℚ) :
    ∀ {s : List (Fin n)}, IsMixingIndexSequence b s →
      ∀ {i : Fin n}, i ∈ s → 0 < mixingFractionalPart b i
  | [], hs, i, hi => False.elim hs
  | i0 :: is, hs, i, hi => by
      -- Positivity holds at the head by definition and propagates along the fractional-part chain.
      rcases hs with ⟨hi0_pos, -, hfracChain⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hi0_pos
      · exact lt_trans hi0_pos (hfracChain.rel_cons hi)

/-- The recursive coefficient vector for the type-one inequality evaluates to
the negative of the raw selected-coordinate sum. -/
private lemma typeOneCoeffAux_dotProduct
    (b : Fin n → ℚ) (x : Fin (n + 1) → ℝ) :
    ∀ prev : ℝ, ∀ s : List (Fin n),
      mixingInequalityTypeOneCoeffAux b prev s ⬝ᵥ x =
        -mixingInequalityTypeOneRawSumAux b x prev s
  | prev, [] => by
      -- The empty sequence contributes no coefficients and no sum.
      simp [mixingInequalityTypeOneCoeffAux, mixingInequalityTypeOneRawSumAux,
        dotProduct]
  | prev, i :: is => by
      -- Split off the newly selected coordinate and reuse the recursive tail evaluation.
      rw [mixingInequalityTypeOneCoeffAux, mixingInequalityTypeOneRawSumAux]
      have hadd :
          (fun j : Fin (n + 1) ↦
              (if j = i.succ then -(mixingFractionalPart b i - prev) else 0) +
                mixingInequalityTypeOneCoeffAux b (mixingFractionalPart b i) is j) ⬝ᵥ x =
            (fun j : Fin (n + 1) ↦
                if j = i.succ then -(mixingFractionalPart b i - prev) else 0) ⬝ᵥ x +
              mixingInequalityTypeOneCoeffAux b (mixingFractionalPart b i) is ⬝ᵥ x := by
        change
          (((fun j : Fin (n + 1) ↦
                if j = i.succ then -(mixingFractionalPart b i - prev) else 0) +
              mixingInequalityTypeOneCoeffAux b (mixingFractionalPart b i) is) ⬝ᵥ x =
            (fun j : Fin (n + 1) ↦
                if j = i.succ then -(mixingFractionalPart b i - prev) else 0) ⬝ᵥ x +
              mixingInequalityTypeOneCoeffAux b (mixingFractionalPart b i) is ⬝ᵥ x)
        exact
          add_dotProduct
            (fun j : Fin (n + 1) ↦
              if j = i.succ then -(mixingFractionalPart b i - prev) else 0)
            (mixingInequalityTypeOneCoeffAux b (mixingFractionalPart b i) is)
            x
      have hsingle :
          (fun j : Fin (n + 1) ↦ if j = i.succ then (-(mixingFractionalPart b i - prev)) else 0) ⬝ᵥ x =
            (-(mixingFractionalPart b i - prev)) * x i.succ := by
        rw [show (fun j : Fin (n + 1) ↦ if j = i.succ then -(mixingFractionalPart b i - prev) else 0) =
          Pi.single i.succ (-(mixingFractionalPart b i - prev)) by
            funext j
            simp [Pi.single_apply], single_dotProduct]
      rw [hadd, hsingle, typeOneCoeffAux_dotProduct]
      ring

/-- The recursive coefficient vector for the type-one inequality vanishes at every
successor coordinate whose index does not belong to the selected list. -/
lemma typeOneCoeffAux_eq_zero_of_not_mem
    (b : Fin n → ℚ) :
    ∀ {prev : ℝ} {s : List (Fin n)} {i : Fin n},
      i ∉ s →
      mixingInequalityTypeOneCoeffAux b prev s i.succ = 0
  | _, [], _, _ => by
      simp [mixingInequalityTypeOneCoeffAux]
  | prev, j :: js, i, hi => by
      have hij : i ≠ j := by
        intro hEq
        exact hi (by simp [hEq])
      have hsucc_ne : i.succ ≠ j.succ := fun hEq ↦ hij (by simpa using hEq)
      have htail : i ∉ js := by
        intro hmem
        exact hi (by simp [hmem])
      simp [mixingInequalityTypeOneCoeffAux, hsucc_ne]
      exact typeOneCoeffAux_eq_zero_of_not_mem b htail

/-- The raw selected-coordinate sum decomposes into the shifted sum and the weighted
floor sum. -/
private lemma typeOneRawSum_eq_shifted_add_floor
    (b : Fin n → ℚ) (x : Fin (n + 1) → ℝ) (s : List (Fin n)) :
    mixingInequalityTypeOneRawSumAux b x 0 s =
      mixingInequalityTypeOneSum b s x + mixingInequalityFloorSum b s := by
  -- Split each selected coordinate into its shifted part plus the floor contribution.
  have haux :
      ∀ prev : ℝ, ∀ t : List (Fin n),
        mixingInequalityTypeOneRawSumAux b x prev t =
          mixingInequalityTypeOneSumAux b x prev t + mixingInequalityFloorSumAux b prev t := by
    intro prev t
    induction t generalizing prev with
    | nil =>
        simp [mixingInequalityTypeOneRawSumAux, mixingInequalityTypeOneSumAux,
          mixingInequalityFloorSumAux]
    | cons i is ih =>
        rw [mixingInequalityTypeOneRawSumAux, mixingInequalityTypeOneSumAux,
          mixingInequalityFloorSumAux, ih]
        ring
  simpa [mixingInequalityTypeOneSum, mixingInequalityFloorSum] using haux 0 s

/-- The type-one normal evaluates to the negative head coordinate minus the raw weighted
sum of the selected successor coordinates. -/
private lemma typeOneCoeff_dotProduct
    (b : Fin n → ℚ) (s : List (Fin n)) (x : Fin (n + 1) → ℝ) :
    mixingInequalityTypeOneCoeff b s ⬝ᵥ x =
      -(x 0 + mixingInequalityTypeOneRawSumAux b x 0 s) := by
  have hcoeff :
      mixingInequalityTypeOneCoeff b s =
        fun j : Fin (n + 1) ↦
          (if j = 0 then (-1 : ℝ) else 0) + mixingInequalityTypeOneCoeffAux b 0 s j := by
    ext j
    simp [mixingInequalityTypeOneCoeff]
  rw [hcoeff]
  have hadd :
      (fun j : Fin (n + 1) ↦
          (if j = 0 then (-1 : ℝ) else 0) + mixingInequalityTypeOneCoeffAux b 0 s j) ⬝ᵥ x =
        (fun j : Fin (n + 1) ↦ if j = 0 then (-1 : ℝ) else 0) ⬝ᵥ x +
          mixingInequalityTypeOneCoeffAux b 0 s ⬝ᵥ x := by
    change
      (((fun j : Fin (n + 1) ↦ if j = 0 then (-1 : ℝ) else 0) +
          mixingInequalityTypeOneCoeffAux b 0 s) ⬝ᵥ x =
        (fun j : Fin (n + 1) ↦ if j = 0 then (-1 : ℝ) else 0) ⬝ᵥ x +
          mixingInequalityTypeOneCoeffAux b 0 s ⬝ᵥ x)
    exact
      add_dotProduct
        (fun j : Fin (n + 1) ↦ if j = 0 then (-1 : ℝ) else 0)
        (mixingInequalityTypeOneCoeffAux b 0 s)
        x
  have hsingle :
      (fun j : Fin (n + 1) ↦ if j = (0 : Fin (n + 1)) then (-1 : ℝ) else 0) ⬝ᵥ x =
        (-1 : ℝ) * x (0 : Fin (n + 1)) := by
    rw [show (fun j : Fin (n + 1) ↦ if j = 0 then (-1 : ℝ) else 0) =
      Pi.single (0 : Fin (n + 1)) (-1 : ℝ) by
        funext j
        simp [Pi.single_apply], single_dotProduct]
  rw [hadd, hsingle, typeOneCoeffAux_dotProduct]
  ring

/-- With a fixed reverse decomposition, the type-two normal evaluates to the type-one
value minus the weighted correction at the first selected successor. -/
private lemma typeTwoCoeff_dotProduct_of_reverse
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hrev : (first :: tail).reverse = last :: revTail) (x : Fin (n + 1) → ℝ) :
    mixingInequalityTypeTwoCoeff b (first :: tail) ⬝ᵥ x =
      -(x 0 + mixingInequalityTypeOneRawSumAux b x 0 (first :: tail) +
        (1 - mixingFractionalPart b last) * x first.succ) := by
  simp only [mixingInequalityTypeTwoCoeff, hrev]
  have hadd :
      (fun j : Fin (n + 1) ↦
          mixingInequalityTypeOneCoeff b (first :: tail) j +
            (if j = first.succ then -(1 - mixingFractionalPart b last) else 0)) ⬝ᵥ x =
        mixingInequalityTypeOneCoeff b (first :: tail) ⬝ᵥ x +
          (fun j : Fin (n + 1) ↦
            if j = first.succ then -(1 - mixingFractionalPart b last) else 0) ⬝ᵥ x := by
    change
      ((mixingInequalityTypeOneCoeff b (first :: tail) +
            (fun j : Fin (n + 1) ↦
              if j = first.succ then -(1 - mixingFractionalPart b last) else 0)) ⬝ᵥ x =
        mixingInequalityTypeOneCoeff b (first :: tail) ⬝ᵥ x +
          (fun j : Fin (n + 1) ↦
            if j = first.succ then -(1 - mixingFractionalPart b last) else 0) ⬝ᵥ x)
    exact
      add_dotProduct
        (mixingInequalityTypeOneCoeff b (first :: tail))
        (fun j : Fin (n + 1) ↦
          if j = first.succ then -(1 - mixingFractionalPart b last) else 0)
        x
  have hsingle :
      (fun j : Fin (n + 1) ↦ if j = first.succ then (-(1 - mixingFractionalPart b last)) else 0) ⬝ᵥ x =
        (-(1 - mixingFractionalPart b last)) * x first.succ := by
    rw [show (fun j : Fin (n + 1) ↦ if j = first.succ then -(1 - mixingFractionalPart b last) else 0) =
      Pi.single first.succ (-(1 - mixingFractionalPart b last)) by
        funext j
        simp [Pi.single_apply], single_dotProduct]
  rw [hadd, typeOneCoeff_dotProduct, hsingle]
  ring

/-- A successor coordinate of the type-one normal equals the recursive coefficient
contribution initialized at zero. -/
lemma typeOneCoeff_apply_succ
    (b : Fin n → ℚ) (s : List (Fin n)) (i : Fin n) :
    mixingInequalityTypeOneCoeff b s i.succ =
      mixingInequalityTypeOneCoeffAux b 0 s i.succ := by
  simp [mixingInequalityTypeOneCoeff]

/-- The first selected successor coordinate of the type-one coefficient
vector is the negative first fractional part. -/
lemma typeOneCoeff_apply_headSucc
    (b : Fin n → ℚ) (first : Fin n) (tail : List (Fin n))
    (hs : IsMixingIndexSequence b (first :: tail)) :
    mixingInequalityTypeOneCoeff b (first :: tail) first.succ =
      -mixingFractionalPart b first := by
  rcases hs with ⟨_, hindexChain, _⟩
  have hfirst_not_mem_tail : first ∉ tail := by
    intro hmem
    exact (lt_irrefl first) (hindexChain.rel_cons hmem)
  -- Unfold only the head selected contribution; the recursive tail vanishes at `first.succ`.
  rw [typeOneCoeff_apply_succ]
  simp [mixingInequalityTypeOneCoeffAux,
    typeOneCoeffAux_eq_zero_of_not_mem b hfirst_not_mem_tail]

/-- With a fixed reverse decomposition, the type-one right-hand side is the negative
last fractional part minus the weighted floor sum. -/
private lemma typeOneRhs_of_reverse
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hrev : (first :: tail).reverse = last :: revTail) :
    mixingInequalityTypeOneRhs b (first :: tail) =
      -mixingFractionalPart b last - mixingInequalityFloorSum b (first :: tail) := by
  simp [mixingInequalityTypeOneRhs, hrev]

/-- With a fixed reverse decomposition, the type-two right-hand side subtracts the
additional first-coordinate floor correction from the type-one right-hand side. -/
private lemma typeTwoRhs_of_reverse
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hrev : (first :: tail).reverse = last :: revTail) :
    mixingInequalityTypeTwoRhs b (first :: tail) =
      -mixingFractionalPart b last - mixingInequalityFloorSum b (first :: tail) -
        (1 - mixingFractionalPart b last) * (⌊b first⌋ : ℝ) := by
  simp [mixingInequalityTypeTwoRhs, hrev]

/-- With a fixed reverse decomposition, the equality face of
the type-one inequality is exactly the shifted scalar equality inside `mixingHull b`. -/
lemma mem_typeOne_face_iff_of_reverse
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hrev : (first :: tail).reverse = last :: revTail) (x : Fin (n + 1) → ℝ) :
    x ∈ face_set
        (mixingHull b)
        (mixingInequalityTypeOneCoeff b (first :: tail))
        (mixingInequalityTypeOneRhs b (first :: tail)) ↔
      x ∈ mixingHull b ∧
        mixingFractionalPart b last =
          x 0 + mixingInequalityTypeOneSum b (first :: tail) x := by
  -- Use the repaired coefficient and rhs bridges so the face condition becomes a single scalar
  -- equality in the local normal form.
  rw [mem_face_set_iff, typeOneCoeff_dotProduct,
    typeOneRhs_of_reverse b first last tail revTail hrev]
  constructor
  · rintro ⟨hxHull, hxEq⟩
    refine ⟨hxHull, ?_⟩
    have hsum := typeOneRawSum_eq_shifted_add_floor b x (first :: tail)
    linarith
  · rintro ⟨hxHull, hxEq⟩
    refine ⟨hxHull, ?_⟩
    have hsum := typeOneRawSum_eq_shifted_add_floor b x (first :: tail)
    linarith

/-- Equality-section membership for the type-one inequality is exactly hull membership plus
equality in the scalar form of the mixing inequality. -/
lemma mem_typeOne_face_iff
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    (x : Fin (n + 1) → ℝ) :
    x ∈ face_set
        (mixingHull b)
        (mixingInequalityTypeOneCoeff b s)
        (mixingInequalityTypeOneRhs b s) ↔
      x ∈ mixingHull b ∧
        match s.reverse with
        | [] => False
        | last :: _ =>
            mixingFractionalPart b last = x 0 + mixingInequalityTypeOneSum b s x := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          -- Fix the reverse shape once and hand the face proof to the repaired adapter.
          simpa [hrev] using
            mem_typeOne_face_iff_of_reverse b first last tail revTail hrev x

/-- With a fixed reverse decomposition, the equality face of
the type-two inequality is exactly the shifted scalar equality inside `mixingHull b`. -/
lemma mem_typeTwo_face_iff_of_reverse
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hrev : (first :: tail).reverse = last :: revTail) (x : Fin (n + 1) → ℝ) :
    x ∈ face_set
        (mixingHull b)
        (mixingInequalityTypeTwoCoeff b (first :: tail))
        (mixingInequalityTypeTwoRhs b (first :: tail)) ↔
      x ∈ mixingHull b ∧
        mixingFractionalPart b last =
          x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
            (1 - mixingFractionalPart b last) * (x first.succ - (⌊b first⌋ : ℝ)) := by
  -- Use the repaired coefficient and rhs bridges so the face condition becomes a single scalar
  -- equality in the local normal form with the first-coordinate correction explicit.
  rw [mem_face_set_iff,
    typeTwoCoeff_dotProduct_of_reverse b first last tail revTail hrev,
    typeTwoRhs_of_reverse b first last tail revTail hrev]
  constructor
  · rintro ⟨hxHull, hxEq⟩
    refine ⟨hxHull, ?_⟩
    have hsum := typeOneRawSum_eq_shifted_add_floor b x (first :: tail)
    linarith
  · rintro ⟨hxHull, hxEq⟩
    refine ⟨hxHull, ?_⟩
    have hsum := typeOneRawSum_eq_shifted_add_floor b x (first :: tail)
    linarith

/-- Equality-section membership for the type-two inequality is exactly hull membership plus
equality in the scalar form of the mixing inequality. -/
lemma mem_typeTwo_face_iff
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    (x : Fin (n + 1) → ℝ) :
    x ∈ face_set
        (mixingHull b)
        (mixingInequalityTypeTwoCoeff b s)
        (mixingInequalityTypeTwoRhs b s) ↔
      x ∈ mixingHull b ∧
        match s, s.reverse with
        | first :: _, last :: _ =>
            mixingFractionalPart b last =
              x 0 + mixingInequalityTypeOneSum b s x +
                (1 - mixingFractionalPart b last) * (x first.succ - (⌊b first⌋ : ℝ))
        | _, _ => False := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          -- Fix the reverse shape once and hand the face proof to the repaired adapter.
          simpa [hrev] using
            mem_typeTwo_face_iff_of_reverse b first last tail revTail hrev x

/-- On an adjacent selected pair in an index-increasing list, the
recursive type-one coefficient equals the negative fractional-part gap at the later
successor coordinate. -/
lemma typeOneCoeffAux_apply_succ_of_adjacent
    (b : Fin n → ℚ) (base : ℝ) (pre : List (Fin n)) (prev curr : Fin n) (suffix : List (Fin n))
    (hindexChain : (pre ++ prev :: curr :: suffix).IsChain (· < ·)) :
    mixingInequalityTypeOneCoeffAux b base (pre ++ prev :: curr :: suffix) curr.succ =
      -(mixingFractionalPart b curr - mixingFractionalPart b prev) := by
  -- adjacent `prev, curr` pair without reopening the full coefficient normal form.
  induction pre generalizing base with
  | nil =>
      have hprev_lt_curr : prev < curr := by
        simpa using hindexChain.rel_cons (by simp)
      have hprev_ne_curr : prev ≠ curr := ne_of_lt hprev_lt_curr
      have hsucc_ne : curr.succ ≠ prev.succ := fun hEq ↦ hprev_ne_curr (by simpa using hEq.symm)
      have hcurr_not_mem_suffix : curr ∉ suffix := by
        intro hmem
        exact (lt_irrefl curr) (hindexChain.tail.rel_cons hmem)
      -- Only the `curr` contribution survives once the tail coordinate is shown to vanish.
      simp [mixingInequalityTypeOneCoeffAux, hsucc_ne,
        typeOneCoeffAux_eq_zero_of_not_mem b hcurr_not_mem_suffix]
  | cons i pre ih =>
      have hi_lt_curr : i < curr := by
        simpa [List.cons_append] using hindexChain.rel_cons (by simp)
      have hi_ne_curr : i ≠ curr := ne_of_lt hi_lt_curr
      have hsucc_ne : curr.succ ≠ i.succ := fun hEq ↦ hi_ne_curr (by simpa using hEq.symm)
      -- The head prefix coordinate is not `curr`, so the recursive tail proof applies directly.
      calc
        mixingInequalityTypeOneCoeffAux b base ((i :: pre) ++ prev :: curr :: suffix)
            curr.succ =
          mixingInequalityTypeOneCoeffAux b (mixingFractionalPart b i)
            (pre ++ prev :: curr :: suffix) curr.succ := by
              simp [mixingInequalityTypeOneCoeffAux, List.cons_append, hsucc_ne]
        _ = -(mixingFractionalPart b curr - mixingFractionalPart b prev) := by
              exact ih (base := mixingFractionalPart b i) hindexChain.tail

/-- The type-two coefficient vector differs from the type-one vector at
the first selected successor coordinate by exactly the head correction term. -/
lemma typeTwoCoeff_apply_headSucc_of_reverse
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hrev : (first :: tail).reverse = last :: revTail) :
    (mixingInequalityTypeTwoCoeff b (first :: tail)) first.succ =
      (mixingInequalityTypeOneCoeff b (first :: tail)) first.succ -
        (1 - mixingFractionalPart b last) := by
  -- Unfold only the one-coordinate correction at `first.succ`.
  simp [mixingInequalityTypeTwoCoeff, hrev]
  ring

/-- On every tail successor coordinate, the type-two coefficient vector
agrees with the type-one vector. -/
lemma typeTwoCoeff_apply_succ_of_mem_tail
    (b : Fin n → ℚ) (first last : Fin n) (tail revTail : List (Fin n))
    (hrev : (first :: tail).reverse = last :: revTail)
    (hindexChain : (first :: tail).IsChain (· < ·))
    {i : Fin n} (hi : i ∈ tail) :
    (mixingInequalityTypeTwoCoeff b (first :: tail)) i.succ =
      (mixingInequalityTypeOneCoeff b (first :: tail)) i.succ := by
  have hfirst_lt_i : first < i := hindexChain.rel_cons hi
  have hne : i ≠ first := ne_of_gt hfirst_lt_i
  -- Tail coordinates do not see the extra type-two correction.
  simp [mixingInequalityTypeTwoCoeff, hrev, hne]

/-- For an admissible mixing index sequence, the linear inequality with coefficient vector
`mixingInequalityTypeOneCoeff b s` is exactly the type-one inequality. -/
theorem typeOneCoeff_iff
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    (x : Fin (n + 1) → ℝ) :
    mixingInequalityTypeOneCoeff b s ⬝ᵥ x ≤ mixingInequalityTypeOneRhs b s ↔
      typeOne b s x := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          -- Normalize both the coefficient inequality and the source inequality to one scalar form.
          rw [typeOne, hrev, typeOneCoeff_dotProduct,
            typeOneRhs_of_reverse b first last tail revTail hrev]
          have hsum := typeOneRawSum_eq_shifted_add_floor b x (first :: tail)
          constructor
          · intro hineq
            linarith
          · intro hineq
            linarith

/-- For an admissible mixing index sequence, the linear inequality with coefficient vector
`mixingInequalityTypeTwoCoeff b s` is exactly the type-two inequality. -/
theorem typeTwoCoeff_iff
    (b : Fin n → ℚ) (s : List (Fin n)) (hs : IsMixingIndexSequence b s)
    (x : Fin (n + 1) → ℝ) :
    mixingInequalityTypeTwoCoeff b s ⬝ᵥ x ≤ mixingInequalityTypeTwoRhs b s ↔
      typeTwo b s x := by
  cases s with
  | nil =>
      cases hs
  | cons first tail =>
      cases hrev : (first :: tail).reverse with
      | nil =>
          simp at hrev
      | cons last revTail =>
          -- Normalize both the coefficient inequality and the source inequality to one scalar form.
          rw [typeTwoCoeff_dotProduct_of_reverse b first last tail revTail hrev,
            typeTwoRhs_of_reverse b first last tail revTail hrev]
          have hsum := typeOneRawSum_eq_shifted_add_floor b x (first :: tail)
          constructor
          · intro hineq
            have hsrc :
                mixingFractionalPart b last ≤
                  x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                    (1 - mixingFractionalPart b last) *
                      (x first.succ - (⌊b first⌋ : ℝ)) := by
              linarith
            simpa [typeTwo, hrev] using hsrc
          · intro hineq
            have hsrc :
                mixingFractionalPart b last ≤
                  x 0 + mixingInequalityTypeOneSum b (first :: tail) x +
                    (1 - mixingFractionalPart b last) *
                      (x first.succ - (⌊b first⌋ : ℝ)) := by
              simpa [typeTwo, hrev] using hineq
            linarith

end MixingInequality

end
