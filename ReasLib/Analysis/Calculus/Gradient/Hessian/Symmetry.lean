/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Symmetry of the derivative of a within-set gradient

Let `U` be an open neighborhood of `x` in a real Hilbert space and suppose
`f` is Fréchet differentiable within `U` near `x`. Any Fréchet derivative of
`gradientWithin f U` at `x` within `U` is symmetric and self-adjoint.
The proof transfers symmetry of the second Fréchet derivative through the
Riesz correspondence.
-/

public section

open Filter InnerProductSpace Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On an open neighborhood `U` of `x` in a real Hilbert space, suppose `f` is Fréchet
differentiable within `U` near `x`. The Fréchet derivative `A` of `gradientWithin f U`
at `x` within `U` is then symmetric: `⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ` for all `u` and `v`. -/
theorem HasFDerivWithinAt.isSymmetric_gradientWithin
    {f : H → ℝ} {U : Set H} {x : H} {A : H →L[ℝ] H}
    (hA : HasFDerivWithinAt (gradientWithin f U) A U x)
    (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ᶠ y in nhds x, DifferentiableWithinAt ℝ f U y) :
    (A : H →ₗ[ℝ] H).IsSymmetric := by
  let f' : H → H →L[ℝ] ℝ := fun y ↦ toDualMap ℝ H (gradientWithin f U y)
  -- Near `x`, the Riesz image of the gradient is the Fréchet derivative of `f`.
  have hf' : ∀ᶠ y in nhds x, HasFDerivAt f (f' y) y := by
    filter_upwards [hU.mem_nhds hx, hf] with y hyU hyf
    have hy_grad : HasGradientWithinAt f (gradientWithin f U y) U y := hyf.hasGradientWithinAt
    have hy_deriv : HasFDerivAt f (toDual ℝ H (gradientWithin f U y)) y :=
      hy_grad.hasFDerivWithinAt.hasFDerivAt (hU.mem_nhds hyU)
    simpa only [f', toDual_apply_eq_toDualMap_apply] using hy_deriv
  -- The derivative of the dual-valued field is the Riesz image of the Hessian operator.
  have hA' : HasFDerivAt f' ((toDualMap ℝ H).toContinuousLinearMap.comp A) x := by
    have hA_at : HasFDerivAt (gradientWithin f U) A x := hA.hasFDerivAt (hU.mem_nhds hx)
    exact (toDualMap ℝ H).toContinuousLinearMap.hasFDerivAt.comp x hA_at
  -- Symmetry of the second derivative gives the Hessian inner-product identity.
  intro u v
  have hs := second_derivative_symmetric_of_eventually_of_real hf' hA' u v
  change ⟪A u, v⟫_ℝ = ⟪A v, u⟫_ℝ at hs
  exact hs.trans (real_inner_comm u (A v))

/-- If `U` is an open neighborhood of `x` in a real Hilbert space and `f` is Fréchet
differentiable within `U` near `x`, then any Fréchet derivative `A` of `gradientWithin f U`
at `x` within `U` is self-adjoint. -/
theorem HasFDerivWithinAt.isSelfAdjoint_gradientWithin
    {f : H → ℝ} {U : Set H} {x : H} {A : H →L[ℝ] H}
    (hA : HasFDerivWithinAt (gradientWithin f U) A U x)
    (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ᶠ y in nhds x, DifferentiableWithinAt ℝ f U y) :
    IsSelfAdjoint A :=
  (hA.isSymmetric_gradientWithin hU hx hf).isSelfAdjoint
