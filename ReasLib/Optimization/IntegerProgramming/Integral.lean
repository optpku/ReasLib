/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Analysis.Convex.Extreme

import Mathlib
public import ReasLib.Optimization.MixedInteger

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic

/-!
# Integral sets of real vectors

A set of real-valued functions is integral if it equals the convex hull of its
integer-valued points. Integral sets are convex and include singletons at integer
points. In finite dimensions their extreme points are integral. Coordinate
relabeling and translation by an integer vector preserve integrality.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 4.1.
-/

public section

namespace ReasLib.Optimization.IntegerProgramming

/-- A subset of `ι → ℝ` is integral when it equals the convex hull of its integer-valued points. -/
def is_integral {ι : Type*} (P : Set (ι → ℝ)) : Prop :=
  P =
    convexHull ℝ
      (P ∩ Set.range (fun z : ι → ℤ ↦ Int.cast ∘ z))

/-- A set of real-valued functions is integral exactly when it equals the convex hull of its integer-valued points. -/
theorem is_integral_iff {ι : Type*} {P : Set (ι → ℝ)} :
    is_integral P ↔
      P =
        convexHull ℝ
          (P ∩ Set.range (fun z : ι → ℤ ↦ Int.cast ∘ z)) :=
  Iff.rfl

/-- The singleton of an integer-valued real function is integral. -/
theorem is_integral_singleton {ι : Type*} {x : ι → ℝ}
    (hx : x ∈ Set.range (fun z : ι → ℤ ↦ Int.cast ∘ z)) :
    is_integral ({x} : Set (ι → ℝ)) := by
  rw [is_integral_iff, Set.singleton_inter_of_mem hx, convexHull_singleton]

/-- Every integral set of real-valued functions is convex. -/
theorem is_integral.convex {ι : Type*} {P : Set (ι → ℝ)} (hP : is_integral P) :
    Convex ℝ P := by
  rw [hP]
  exact convex_convexHull ℝ _

/-- Relabeling coordinates maps the integer-valued functions onto the integer-valued functions. -/
private theorem funCongrLeft_symm_image_integerPoints
    {α β : Type*} (e : α ≃ β) :
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm) ''
        Set.range (fun z : α → ℤ ↦ Int.cast ∘ z) =
      Set.range (fun z : β → ℤ ↦ Int.cast ∘ z) := by
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    refine ⟨z ∘ e.symm, ?_⟩
    funext b
    simp
  · rintro ⟨z, rfl⟩
    refine ⟨Int.cast ∘ z ∘ e, ?_, ?_⟩
    · exact ⟨z ∘ e, rfl⟩
    · funext b
      simp

/-- Relabeling the coordinates of an integral set of real-valued functions preserves integrality. -/
theorem is_integral.image_funCongrLeft
    {α β : Type*} (e : α ≃ β)
    {P : Set (α → ℝ)} (hP : is_integral P) :
    is_integral ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' P) := by
  rw [is_integral_iff] at hP ⊢
  calc
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' P
      = (LinearEquiv.funCongrLeft ℝ ℝ e.symm) ''
          convexHull ℝ
            (P ∩ Set.range (fun z : α → ℤ ↦ Int.cast ∘ z)) := by
          exact congrArg (Set.image (LinearEquiv.funCongrLeft ℝ ℝ e.symm)) hP
    _ = convexHull ℝ
          ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) ''
            (P ∩ Set.range (fun z : α → ℤ ↦ Int.cast ∘ z))) := by
          simpa using
            (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap.image_convexHull
              (P ∩ Set.range (fun z : α → ℤ ↦ Int.cast ∘ z))
    _ = convexHull ℝ
          ((LinearEquiv.funCongrLeft ℝ ℝ e.symm) '' P ∩
            Set.range (fun z : β → ℤ ↦ Int.cast ∘ z)) := by
          rw [Set.image_inter (LinearEquiv.funCongrLeft ℝ ℝ e.symm).injective,
            funCongrLeft_symm_image_integerPoints]

end ReasLib.Optimization.IntegerProgramming

open scoped BigOperators Matrix

section
variable {m n : ℕ}

/-- An extreme point of an integral set must itself be an integer vector,
because extreme points of a convex hull already lie in the generating set. -/
lemma ReasLib.Optimization.IntegerProgramming.is_integral.mem_integerVectors_of_mem_extremePoints
    {P : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hP : is_integral P)
    (hx : x ∈ P.extremePoints ℝ) :
    x ∈ integerVectors n := by
  have hx' := hx
  rw [is_integral_iff.mp hP] at hx'
  obtain ⟨z, hz⟩ := (extremePoints_convexHull_subset hx').2
  exact mem_integerVectors_iff.mpr ⟨z, hz.symm⟩

open ReasLib.Optimization.IntegerProgramming
open scoped Pointwise

/-- Translating by `a` and then by `-a` returns the original set. -/
private theorem integer_translation_neg_cancel
    (a : Fin n → ℤ) (P : Set (Fin n → ℝ)) :
    (fun j ↦ ((-a j : ℤ) : ℝ)) +ᵥ ((fun j ↦ (a j : ℝ)) +ᵥ P) = P := by
  -- Unfold both translations and cancel the two integral shifts coordinatewise.
  ext x
  constructor
  · intro hx
    rw [Set.mem_vadd_set] at hx
    rcases hx with ⟨y, hy, rfl⟩
    rw [Set.mem_vadd_set] at hy
    rcases hy with ⟨z, hz, rfl⟩
    convert hz using 1
    funext j
    simp
  · intro hx
    rw [Set.mem_vadd_set]
    refine ⟨fun j ↦ (a j : ℝ) + x j, ?_, ?_⟩
    · rw [Set.mem_vadd_set]
      exact ⟨x, hx, rfl⟩
    · funext j
      simp [vadd_eq_add]

/-- Translating an integral set by an integral vector preserves
integrality. -/
theorem is_integral_translate
    (a : Fin n → ℤ) {P : Set (Fin n → ℝ)} (hP : is_integral P) :
    is_integral ((fun j ↦ (a j : ℝ)) +ᵥ P) := by
  have hLattice : integerVectors n = Set.range (fun z : Fin n → ℤ ↦ Int.cast ∘ z) := by
    ext x
    rw [mem_integerVectors_iff]
    exact exists_congr fun _ ↦ eq_comm
  rw [is_integral_iff, ← hLattice] at hP ⊢
  -- Translate the convex hull of the integer points.
  calc
    (fun j ↦ (a j : ℝ)) +ᵥ P
        = (fun j ↦ (a j : ℝ)) +ᵥ convexHull ℝ (P ∩ integerVectors n) := by
          exact congrArg (fun s ↦ (fun j ↦ (a j : ℝ)) +ᵥ s) hP
    _ = convexHull ℝ ((fun j ↦ (a j : ℝ)) +ᵥ (P ∩ integerVectors n)) := by
      symm
      exact convexHull_vadd (fun j ↦ (a j : ℝ)) (P ∩ integerVectors n)
    _ = convexHull ℝ (((fun j ↦ (a j : ℝ)) +ᵥ P) ∩ integerVectors n) :=
      congrArg (convexHull ℝ) (integral_points_translate_eq a P).symm

/-- A set is integral if and only if its translate by an integral vector is integral. -/
theorem is_integral_translate_iff
    (a : Fin n → ℤ) (P : Set (Fin n → ℝ)) :
    is_integral ((fun j ↦ (a j : ℝ)) +ᵥ P) ↔ is_integral P := by
  constructor
  · intro h
    -- Translate back by `-a` to recover the original set.
    have hBack :
        is_integral ((fun j ↦ ((-a j : ℤ) : ℝ)) +ᵥ ((fun j ↦ (a j : ℝ)) +ᵥ P)) :=
      is_integral_translate (-a) h
    rw [integer_translation_neg_cancel a P] at hBack
    exact hBack
  · intro h
    exact is_integral_translate a h

end
