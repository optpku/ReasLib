/-
Source: https://github.com/openai/math
Adapted from openai/math at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
Sources under lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/
* Detector/CylinderSolution.lean and Flow/SuspensionPotentials.lean
* Scalar/ScalarMassSolution.lean and Scalar/PlaneCompactC1L2.lean
-/
import ReasLib.Analysis.FluidMechanics.NavierStokes.ShearFlows.Model

/-! # Spatial and temporal partial derivatives for flow equations -/

namespace OAI.ForcedComputation

noncomputable section

open ShearFlows
open scoped ContDiff

/-- The derivative of a scalar field along the `j`-th coordinate direction. -/
def scalarD (j : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (basis j)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate along the time axis in the space-time product. -/
def partialTimeDerivative (u : ℝ → E → F) (t : ℝ) (x : E) : F :=
  fderiv ℝ (Function.uncurry u) (t, x) (1, 0)

theorem partialTimeDerivative_smooth {u : ℝ → E → F}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) :
    ContDiff ℝ ∞ (Function.uncurry (partialTimeDerivative u)) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem partialTimeDerivative_hasDerivAt {u : ℝ → E → F}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) (x : E) :
    HasDerivAt (fun s => u s x) (partialTimeDerivative u t x) t := by
  have h := (hu.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  exact h

end

end OAI.ForcedComputation
