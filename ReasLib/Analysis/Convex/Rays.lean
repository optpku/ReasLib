module

public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Ext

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
