/-
Source: https://github.com/openai/math
-/

/- Adapted from openai/math, lean/OAI/MathematicalPhysics/NavierStokes/ForcedComputation/Scalar/PlaneImpulseScalar.lean at adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0). -/
import ReasLib.Analysis.SpecialFunctions.SmoothTransition.Interval
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Scalar.PlaneMassConservation
import ReasLib.Analysis.FluidMechanics.NavierStokes.ForcedComputation.Scalar.PlaneUnitImpulse

namespace OAI

/-! The actual unit impulse has nonnegative integrable scalar evolution,
with total mass exactly the prescribed smooth injection ramp. -/

noncomputable section
namespace ForcedComputation.ExpandingDetector
open ShearFlows VelocityDetector Set MeasureTheory
open scoped ContDiff

theorem unitImpulse_scalar_exists (hE : PlaneScalarExistence)
    (ν : ℝ) (hν : 0 < ν) (a : ℝ → Plane → Plane) (p : Plane)
    (ha : ContDiff ℝ ∞ (Function.uncurry a))
    (hc : CompactPlaneCoefficients a (unitImpulse p))
    (hdiv : ∀ t x, PlanarHamiltonian.divergence (a t) x = 0) :
    ∃ w : ℝ → Plane → ℝ, GlobalPlaneScalarSolution ν a (unitImpulse p) w ∧
      (∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x) ∧
      (∀ t, 0 ≤ t → Integrable (w t)) ∧
      (∀ t, 0 ≤ t → (∫ x, w t x) = Real.smoothStep 0 1 t) := by
  obtain ⟨w, hw⟩ := hE.global ν hν a (unitImpulse p) ha (unitImpulse_smooth p) hc
  have hn : ∀ t, 0 ≤ t → ∀ x, 0 ≤ w t x :=
    hw.nonnegative hν.le ha hc (fun t _ x => unitImpulse_nonneg p t x)
  refine ⟨w, hw, hn, ?_, ?_⟩
  · intro t ht
    exact (hw t ht).integrable ht hν.le ha (unitImpulse_smooth p) hc
      (fun s _ x => unitImpulse_nonneg p s x) t ⟨ht, le_rfl⟩
  · intro t ht
    apply (hw t ht).mass_eq_source ht hν.le ha (unitImpulse_smooth p) hc hdiv
      (fun s _ x => unitImpulse_nonneg p s x)
      (Real.smoothStep.contDiff 0 1).continuous.continuousOn
      (Real.smoothStep.eq_zero (by norm_num) le_rfl)
    intro s _
    rw [unitImpulse_mass]
    exact ((Real.smoothStep.contDiff 0 1).differentiable (by simp) s).hasDerivAt

theorem unitImpulse_mass_after {w : ℝ → Plane → ℝ}
    (hm : ∀ t, 0 ≤ t → (∫ x, w t x) = Real.smoothStep 0 1 t)
    {t : ℝ} (ht : 1 ≤ t) : (∫ x, w t x) = 1 := by
  rw [hm t (by linarith), Real.smoothStep.eq_one (by norm_num) ht]

theorem unitImpulse_mass_le_one {w : ℝ → Plane → ℝ}
    (hm : ∀ t, 0 ≤ t → (∫ x, w t x) = Real.smoothStep 0 1 t)
    {t : ℝ} (ht : 0 ≤ t) : (∫ x, w t x) ≤ 1 := by
  rw [hm t ht]
  exact (Real.smoothStep.mem_Icc 0 1 t).2

end ForcedComputation.ExpandingDetector

end

end OAI
