/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
module

public import ReasLib.Analysis.Calculus.Gradient.Estimates
public import ReasLib.Analysis.Convex.QuadraticRemainder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Tactic.NormNum

/-!
# Gradients from quadratic affine-model bounds

Suppose a function on a real Hilbert space differs from its affine model at
each base point by at most `L / 2` times the squared distance. The error is
then little-o of the distance, so the field defining the linear part of the
model is the gradient. The same bound gives an `L`-Lipschitz gradient and
hence a continuously differentiable function.
-/

public section

namespace ReasLib.Analysis.Calculus

open scoped Gradient
open scoped Topology
open Asymptotics

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {L : NNReal} {f : E → ℝ} {g : E → E}
variable (hquad :
  ∀ x y,
    |f y - affineModelAt f g x y| ≤
      (L : ℝ) / 2 * ‖y - x‖ ^ 2)

variable [CompleteSpace E]

include hquad

/-- The quadratic remainder bound upgrades the affine-model error at
`x` from `O(‖y - x‖²)` to `o(‖y - x‖)`. -/
lemma affineModel_remainder_isLittleO
    (x : E) :
    (fun y ↦ f y - affineModelAt f g x y) =o[nhds x] fun y ↦ ‖y - x‖ := by
  let r : E → ℝ := fun y ↦ f y - affineModelAt f g x y
  -- First record the global quadratic estimate as a local `O(‖y - x‖²)` bound near `x`.
  have hBigO :
      r =O[nhds x] fun y ↦ ‖y - x‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound ((L : ℝ) / 2) ?_
    filter_upwards with y
    simpa [r, Real.norm_eq_abs] using hquad x y
  -- A quadratic bound forces zero derivative for the remainder term, which is exactly the desired
  -- little-o statement after simplifying the zero linear part and the vanishing base value.
  have hDeriv0 : HasFDerivAt r (0 : E →L[ℝ] ℝ) x :=
    hBigO.hasFDerivAt (by norm_num : 1 < 2)
  simpa [r] using (hasFDerivAt_iff_isLittleO).mp hDeriv0

/-- On a complete real inner-product space, a global quadratic affine-model remainder
bound forces the prescribed field to give the gradient at every point. -/
theorem hasGradientAt_of_affineModel_bound
    (x : E) :
    HasGradientAt f (g x) x := by
  exact hasGradientAt_iff_sub_affineApproximation_isLittleO.mpr
    (by simpa only [affineModelAt_apply] using affineModel_remainder_isLittleO hquad x)

/-- A pointwise gradient field with a global Lipschitz bound gives a
continuous Fréchet derivative field, hence a `C¹` function. -/
lemma contDiff_one_of_hasGradientAt_of_lipschitz
    (hgrad : ∀ x, HasGradientAt f (g x) x)
    (hLip : LipschitzWith L g) :
    ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x ↦ (InnerProductSpace.toDual ℝ E) (g x), ?_, ?_⟩
  · -- Transport the Lipschitz field through the Riesz map to obtain a continuous derivative field.
    exact (LinearIsometryEquiv.continuous (InnerProductSpace.toDual ℝ E)).comp hLip.continuous
  · -- Each pointwise gradient witness packages directly as the corresponding Fréchet derivative.
    intro x
    simpa using (hgrad x).hasFDerivAt

/-- On a complete real inner-product space, the totalized gradient agrees everywhere
with the field in a global quadratic affine-model remainder bound. -/
theorem gradient_eq_of_affineModel_bound :
    ∇ f = g := by
  exact gradient_eq (hasGradientAt_of_affineModel_bound hquad)

/-- On a complete real inner-product space, a global quadratic affine-model remainder bound
with modulus `L / 2` implies continuous differentiability with an `L`-Lipschitz gradient. -/
theorem contDiff_one_lipschitz_gradient_of_affineModel_bound :
    ContDiff ℝ 1 f ∧ LipschitzWith L (∇ f) := by
  -- Reuse the local affine-approximation bridge to recover the intended gradient field everywhere.
  have hgrad : ∀ x, HasGradientAt f (g x) x :=
    hasGradientAt_of_affineModel_bound hquad
  -- The quadratic remainder bound also gives the global Lipschitz estimate for the field.
  have hLip : LipschitzWith L g :=
    ReasLib.Analysis.Convex.lipschitzWith_of_affineModel_bound hquad
  refine ⟨contDiff_one_of_hasGradientAt_of_lipschitz (hquad := hquad) hgrad hLip, ?_⟩
  -- Finally rewrite the canonical totalized gradient to the recovered field `g`.
  simpa [gradient_eq_of_affineModel_bound hquad] using hLip

end

end ReasLib.Analysis.Calculus
