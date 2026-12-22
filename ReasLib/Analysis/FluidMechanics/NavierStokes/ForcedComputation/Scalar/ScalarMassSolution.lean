/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Scalar/ScalarMassSolution.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.PartialDerivatives
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Scalar.ScalarMassEvolution
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Detector.TriangularFluid

namespace OAI

/-! The mass identity at every nonnegative time of a smooth global scalar
solution. Only the equation at that time is needed. -/

noncomputable section
namespace ForcedComputation.VelocityDetector
open ShearFlows Set MeasureTheory
open scoped ContDiff

theorem GlobalTorusScalarSolution.mass_hasDerivAt {ν : ℝ}
    {a : ℝ → Plane → Plane} {h w : ℝ → Plane → ℝ} {w₀ : Plane → ℝ}
    (hs : GlobalTorusScalarSolution ν a h w w₀)
    (hw : ContDiff ℝ ∞ (Function.uncurry w))
    (ha : ∀ t, ContDiff ℝ ∞ (a t))
    (hpa : ∀ t, PlanePeriodic (a t))
    (hdiv : ∀ t x, PlanarHamiltonian.divergence (a t) x = 0)
    (hh : ∀ t, Continuous (h t)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (scalarMass w) (scalarMass h t) t := by
  have hd := scalarMass_hasDerivAt hw.continuous
    (partialTimeDerivative_smooth hw).continuous (partialTimeDerivative_hasDerivAt hw) t
  have he (x : Plane) : partialTimeDerivative w t x =
      scalarGenerator ν (a t) (w t) x + h t x := by
    rw [← (partialTimeDerivative_hasDerivAt hw t x).deriv]
    exact hs.deriv_eq hw ht x
  have hws : ContDiff ℝ ∞ (w t) := hw.comp (contDiff_const.prodMk contDiff_id)
  have hG : Continuous (fun x => scalarGenerator ν (a t) (w t) x) := by
    apply Continuous.sub
    · apply Continuous.const_mul
      apply continuous_finsetSum
      intro j _
      exact (PlanarHamiltonian.spatialD_smooth j
        (PlanarHamiltonian.spatialD_smooth j hws)).continuous
    · exact ((hws.fderiv_right (m := ∞) (by simp)).clm_apply (ha t)).continuous
  have hi : scalarMass (partialTimeDerivative w) t = scalarMass h t := by
    unfold scalarMass
    simp_rw [he]
    rw [integral_add hG.integrableOn_Icc (hh t).integrableOn_Icc,
      scalarGenerator_integral_zero (ha t) hws (hpa t)
        ((hs t ht).periodic t ⟨ht, le_rfl⟩) (hdiv t) ν, zero_add]
  exact hi ▸ hd

end ForcedComputation.VelocityDetector

end

end OAI
