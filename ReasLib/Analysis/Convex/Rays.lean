/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.Defs
public import ReasLib.Analysis.Convex.RecessionRay
import Mathlib.Tactic.Ext

/-!
# Rays, lines, and unbounded sublevel sets

A ray consists of the nonnegative multiples of a nonzero vector, and
a line consists of all its real multiples. An affine upper bound with
negative slope along a forward ray makes the objective unbounded below.
If the objective stays at or below its initial value on the ray, the
whole ray lies in the corresponding sublevel set. In a real normed
space a nonzero ray direction makes that sublevel set unbounded and infinite.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 5.
-/

@[expose] public section

open Set
open scoped Pointwise

universe u

section

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

/-- A ray is a set of nonnegative real multiples of a nonzero vector. -/
def IsRay (C : Set X) : Prop :=
  ∃ u : X, u ≠ 0 ∧ C = (Ici (0 : ℝ) : Set ℝ) • ({u} : Set X)

/-- A set is a ray exactly when it is a set of nonnegative multiples of a nonzero vector. -/
theorem isRay_iff {C : Set X} :
    IsRay C ↔ ∃ u : X, u ≠ 0 ∧ C = (Ici (0 : ℝ) : Set ℝ) • ({u} : Set X) :=
  Iff.rfl

/-- A line is the span of a nonzero vector. -/
def IsLine (C : Set X) : Prop :=
  ∃ u : X, u ≠ 0 ∧ C = (↑(ℝ ∙ u) : Set X)

/-- A set is a line exactly when it is the span of a nonzero vector. -/
theorem isLine_iff {C : Set X} :
    IsLine C ↔ ∃ u : X, u ≠ 0 ∧ C = (↑(ℝ ∙ u) : Set X) :=
  Iff.rfl

/-- A line is equivalently the set of all real multiples of a nonzero singleton. -/
theorem isLine_iff_eq_univ_smul_singleton {C : Set X} :
    IsLine C ↔ ∃ u : X, u ≠ 0 ∧ C = (univ : Set ℝ) • ({u} : Set X) := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    ext x
    simp [Submodule.mem_span_singleton]
  · rintro ⟨u, hu, hC⟩
    refine ⟨u, hu, hC.trans ?_⟩
    ext x
    simp [Submodule.mem_span_singleton]

end
