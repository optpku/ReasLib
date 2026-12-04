/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Test vector fields on the unit square

This module defines the closed unit square and its coordinate faces. It proves
that within-set derivatives are unique on the square and bundles `C¹` test
fields with Euclidean norm bounded by one and with both components zero on the
boundary. Their divergence is the sum of the within-set derivatives of the
components in their respective coordinate directions.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002).
-/

public section

namespace VariationalRegularization

/-- The unit square `[0,1] × [0,1]` in `ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- A point lies in the closed unit square exactly when both coordinates lie in `[0,1]`. -/
theorem mem_unitSquare (p : ℝ × ℝ) :
    p ∈ unitSquare ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
  unfold unitSquare
  exact Set.mem_prod

/-- The unit square is the product of two closed unit intervals. -/
lemma unitSquare_eq_prod :
    unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext p
  exact mem_unitSquare p

/-- The closed unit square has unique within-derivatives at every point. -/
lemma unitSquare_uniqueDiffOn : UniqueDiffOn ℝ unitSquare := by
  -- Rewrite the unit square as the canonical rectangle `Icc (0,0) (1,1)`.
  have hunit :
      unitSquare = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    exact unitSquare_eq_prod
  rw [hunit]
  exact uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one

/-- The boundary of the closed unit square consists of its points with at least one
coordinate equal to `0` or `1`. -/
def unitSquareBoundary : Set (ℝ × ℝ) :=
  {p | p ∈ unitSquare ∧ (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1)}

/-- A point lies on the boundary of the unit square exactly when both coordinates lie in
`[0,1]` and at least one coordinate equals an endpoint. -/
theorem mem_unitSquareBoundary (p : ℝ × ℝ) :
    p ∈ unitSquareBoundary ↔
      p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1) := by
  change (p ∈ unitSquare ∧ _) ↔ _
  rw [mem_unitSquare, and_assoc]

noncomputable section

/-- A test vector field whose two components are `C¹` on the closed unit square, whose
Euclidean magnitude is at most `1` there, and whose components vanish along the boundary. -/
structure UnitSquareTestField where
  v₁ : ℝ × ℝ → ℝ
  v₂ : ℝ × ℝ → ℝ
  contDiffOn_v₁ : ContDiffOn ℝ 1 v₁ unitSquare
  contDiffOn_v₂ : ContDiffOn ℝ 1 v₂ unitSquare
  norm_le_one :
    ∀ p, p ∈ unitSquare → Real.sqrt (v₁ p ^ 2 + v₂ p ^ 2) ≤ 1
  eq_zero_of_mem_boundary : ∀ p, p ∈ unitSquareBoundary → v₁ p = 0 ∧ v₂ p = 0

namespace UnitSquareTestField

/-- Bundle two component functions that are `C¹` on the unit square, have combined Euclidean
magnitude at most `1` there, and both vanish along its boundary. -/
def ofComponents
    (v₁ v₂ : ℝ × ℝ → ℝ)
    (contDiffOn_v₁ : ContDiffOn ℝ 1 v₁ unitSquare)
    (contDiffOn_v₂ : ContDiffOn ℝ 1 v₂ unitSquare)
    (norm_le_one : ∀ p, p ∈ unitSquare → Real.sqrt (v₁ p ^ 2 + v₂ p ^ 2) ≤ 1)
    (eq_zero_of_mem_boundary : ∀ p, p ∈ unitSquareBoundary → v₁ p = 0 ∧ v₂ p = 0) :
    UnitSquareTestField :=
  { v₁ := v₁
    v₂ := v₂
    contDiffOn_v₁ := contDiffOn_v₁
    contDiffOn_v₂ := contDiffOn_v₂
    norm_le_one := norm_le_one
    eq_zero_of_mem_boundary := eq_zero_of_mem_boundary }

/-- Both components of a test field are `C¹` on the unit square, their Euclidean magnitude
is at most `1` there, and both vanish at each boundary point. -/
theorem spec (v : UnitSquareTestField) :
    (ContDiffOn ℝ 1 v.v₁ unitSquare ∧ ContDiffOn ℝ 1 v.v₂ unitSquare) ∧
      (∀ p, p ∈ unitSquare → Real.sqrt (v.v₁ p ^ 2 + v.v₂ p ^ 2) ≤ 1) ∧
      (∀ p, p ∈ unitSquareBoundary → v.v₁ p = 0 ∧ v.v₂ p = 0) := by
  exact ⟨⟨v.contDiffOn_v₁, v.contDiffOn_v₂⟩, v.norm_le_one, v.eq_zero_of_mem_boundary⟩

end UnitSquareTestField

/-- The divergence of a unit-square test field at an ambient point is the sum of its first
component’s within-derivative along `(1, 0)` and its second component’s within-derivative along
`(0, 1)`, both taken within the closed square. -/
@[expose]
def unitSquareDivergence (v : UnitSquareTestField) (p : ℝ × ℝ) : ℝ :=
  fderivWithin ℝ v.v₁ unitSquare p (1, 0) + fderivWithin ℝ v.v₂ unitSquare p (0, 1)

/-- The divergence equals the sum of the within-derivatives of the two components in their
respective coordinate directions. -/
theorem unitSquareDivergence_def (v : UnitSquareTestField) (p : ℝ × ℝ) :
    unitSquareDivergence v p =
      fderivWithin ℝ v.v₁ unitSquare p (1, 0) +
        fderivWithin ℝ v.v₂ unitSquare p (0, 1) := rfl

end

end VariationalRegularization
