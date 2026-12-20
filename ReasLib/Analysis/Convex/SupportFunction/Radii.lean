/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Compact
public import ReasLib.Analysis.Convex.Subdifferential.WithTop

/-!
# Inner and outer radii of a support-function subdifferential

For the real support function of a convex body, this module describes the subdifferential
at zero by the global affine minorant inequality. The inner and outer radii are the
supremum of the positive radii of closed balls centered at zero contained in the
subdifferential and the infimum of those whose balls contain it, respectively.
Their quotient is positive and at most one when the inner radius is positive and
at most the outer radius.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 7.
-/

@[expose] public section

noncomputable section

namespace ConvexBody

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The subdifferential `∂F(0)` of the real-valued support function of `Q₂`. -/
abbrev supportFunctionSubdifferentialAtZero (Q2 : ConvexBody E) : Set E :=
  subdifferentialWithin (Set.univ : Set E) Q2.supportFunctionReal (0 : E)

/-- A vector is a subgradient of the real support function of `Q₂` at zero exactly when its
affine minorant at zero lies below the support function on the whole space. -/
@[simp] theorem mem_supportFunctionSubdifferentialAtZero_iff
    {Q2 : ConvexBody E} {g : E} :
    g ∈ Q2.supportFunctionSubdifferentialAtZero ↔
      ∀ y : E, Q2.supportFunctionReal y ≥ Q2.supportFunctionReal 0 + inner ℝ g (y - 0) := by
  change g ∈ subdifferentialWithin (Set.univ : Set E) Q2.supportFunctionReal (0 : E) ↔
      ∀ y : E, Q2.supportFunctionReal y ≥ Q2.supportFunctionReal 0 + inner ℝ g (y - 0)
  simpa using
    (mem_subdifferentialWithin_iff :
      g ∈ subdifferentialWithin (Set.univ : Set E) Q2.supportFunctionReal (0 : E) ↔
        (0 : E) ∈ (Set.univ : Set E) ∧
          ∀ ⦃y : E⦄, y ∈ (Set.univ : Set E) →
            Q2.supportFunctionReal y ≥ Q2.supportFunctionReal 0 + inner ℝ g (y - 0))

/-- The positive Euclidean radii whose closed balls are contained in `∂F(0)`. -/
def gammaZeroRadii (Q2 : ConvexBody E) : Set ℝ :=
  {r | 0 < r ∧ Metric.closedBall (0 : E) r ⊆ Q2.supportFunctionSubdifferentialAtZero}

/-- Membership in `gammaZeroRadii` means that the closed Euclidean ball of radius `r` is contained
in `∂F(0)`. -/
theorem mem_gammaZeroRadii_iff {Q2 : ConvexBody E} {r : ℝ} :
    r ∈ Q2.gammaZeroRadii ↔
      0 < r ∧ Metric.closedBall (0 : E) r ⊆ Q2.supportFunctionSubdifferentialAtZero :=
  Iff.rfl

/-- The positive Euclidean radii whose closed balls contain `∂F(0)`. -/
def gammaOneRadii (Q2 : ConvexBody E) : Set ℝ :=
  {r | 0 < r ∧ Q2.supportFunctionSubdifferentialAtZero ⊆ Metric.closedBall (0 : E) r}

/-- Membership in `gammaOneRadii` means that `∂F(0)` is contained in the closed Euclidean ball of
radius `r`. -/
theorem mem_gammaOneRadii_iff {Q2 : ConvexBody E} {r : ℝ} :
    r ∈ Q2.gammaOneRadii ↔
      0 < r ∧ Q2.supportFunctionSubdifferentialAtZero ⊆ Metric.closedBall (0 : E) r :=
  Iff.rfl

/-- The inner Euclidean radius `γ₀(F)` of `∂F(0)`, formalized as the supremum of the admissible
inscribed radii. -/
def gammaZero (Q2 : ConvexBody E) : ℝ :=
  sSup Q2.gammaZeroRadii

/-- Expanding `gammaZero` gives the supremum of the radii whose closed balls lie in `∂F(0)`. -/
theorem gammaZero_eq_sSup (Q2 : ConvexBody E) :
    Q2.gammaZero = sSup Q2.gammaZeroRadii :=
  rfl

/-- The outer Euclidean radius `γ₁(F)` of `∂F(0)`, formalized as the infimum of the admissible
enclosing radii. -/
def gammaOne (Q2 : ConvexBody E) : ℝ :=
  sInf Q2.gammaOneRadii

/-- Expanding `gammaOne` gives the infimum of the radii whose closed balls contain `∂F(0)`. -/
theorem gammaOne_eq_sInf (Q2 : ConvexBody E) :
    Q2.gammaOne = sInf Q2.gammaOneRadii :=
  rfl

/-- The relative-scale ratio of the real support function of `Q₂` is the inner radius
`γ₀(F)` divided by the outer radius `γ₁(F)` of its subdifferential at zero. -/
def relativeScaleRatio (Q2 : ConvexBody E) : ℝ :=
  Q2.gammaZero / Q2.gammaOne

/-- Expanding `relativeScaleRatio` recovers the quotient `γ₀(F) / γ₁(F)`. -/
theorem relativeScaleRatio_eq (Q2 : ConvexBody E) :
    Q2.relativeScaleRatio = Q2.gammaZero / Q2.gammaOne :=
  rfl

/-- If the inner radius is positive and does not exceed the outer radius, then the relative-scale
ratio is positive and at most `1`. -/
theorem relativeScaleRatio_pos_and_le_one
    (Q2 : ConvexBody E)
    (hγ0 : 0 < Q2.gammaZero)
    (hγ01 : Q2.gammaZero ≤ Q2.gammaOne) :
    0 < Q2.relativeScaleRatio ∧ Q2.relativeScaleRatio ≤ 1 := by
  rw [relativeScaleRatio_eq]
  have hγ1 : 0 < Q2.gammaOne := lt_of_lt_of_le hγ0 hγ01
  constructor
  · exact div_pos hγ0 hγ1
  · have hγ1_inv : 0 < Q2.gammaOne⁻¹ := inv_pos.mpr hγ1
    simpa [div_eq_mul_inv, hγ1.ne'] using
      mul_le_mul_of_nonneg_right hγ01 hγ1_inv.le

end ConvexBody

end

end
