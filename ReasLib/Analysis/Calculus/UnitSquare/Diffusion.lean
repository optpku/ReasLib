/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import ReasLib.Analysis.Calculus.UnitSquare.Gradient

/-!
# Weighted diffusion on the unit square

The homogeneous Neumann condition is expressed by vanishing coordinate
within-derivatives on the corresponding edges of the square. The weighted
diffusion operator applies the negative within-divergence to the gradient of
the input multiplied by a scalar weight. At each point the weight is the
derivative of the penalty response evaluated at the squared within-gradient
magnitude of the current state.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 8.
-/

public section

noncomputable section

namespace VariationalRegularization

/-- The homogeneous Neumann boundary condition on the closed unit square: the first
within-partial of `f` vanishes on the vertical edges, and the second within-partial
vanishes on the horizontal edges. -/
@[expose]
def hasVanishingNormalDerivativeOnUnitSquareBoundary (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ p, p ∈ unitSquareBoundary →
    ((p.1 = 0 ∨ p.1 = 1) → unitSquarePartialX f p = 0) ∧
      ((p.2 = 0 ∨ p.2 = 1) → unitSquarePartialY f p = 0)

/-- The homogeneous Neumann condition holds exactly when the respective normal
within-partial vanishes on each vertical and horizontal edge. -/
theorem hasVanishingNormalDerivativeOnUnitSquareBoundary_def (f : ℝ × ℝ → ℝ) :
    hasVanishingNormalDerivativeOnUnitSquareBoundary f ↔
      ∀ p, p ∈ unitSquareBoundary →
        ((p.1 = 0 ∨ p.1 = 1) → unitSquarePartialX f p = 0) ∧
          ((p.2 = 0 ∨ p.2 = 1) → unitSquarePartialY f p = 0) := by
  -- This is the exposed predicate definition for the boundary condition.
  rfl

/-- The weighted diffusion of `u` is minus the sum of the coordinate within-partials
of the corresponding flux components. Each component is the within-partial of `u`
in that direction weighted by `deriv ψ` at the squared within-gradient of `f`. -/
@[expose]
def unitSquareWeightedDiffusion
    (ψ : ℝ → ℝ) (f u : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦
    -unitSquarePartialX
        (fun q ↦ deriv ψ (unitSquareGradientSq f q) * unitSquarePartialX u q) p -
      unitSquarePartialY
        (fun q ↦ deriv ψ (unitSquareGradientSq f q) * unitSquarePartialY u q) p

/-- At each point, the weighted diffusion of `u` is the negative sum of the
first within-partial of the weighted horizontal flux and the second within-partial
of the weighted vertical flux. -/
theorem unitSquareWeightedDiffusion_apply
    (ψ : ℝ → ℝ) (f u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    unitSquareWeightedDiffusion ψ f u p =
      -unitSquarePartialX
          (fun q ↦ deriv ψ (unitSquareGradientSq f q) * unitSquarePartialX u q) p -
        unitSquarePartialY
          (fun q ↦ deriv ψ (unitSquareGradientSq f q) * unitSquarePartialY u q) p := by
  -- This theorem just unfolds the weighted diffusion operator.
  rfl

end VariationalRegularization
