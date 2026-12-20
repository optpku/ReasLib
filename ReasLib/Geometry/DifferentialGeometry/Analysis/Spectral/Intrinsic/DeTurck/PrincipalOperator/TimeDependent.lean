/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.Local
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Bounds

/-! # Time-dependent principal operators

Use the same almost-everywhere representative of the metric perturbation
at every Sobolev order. Its values stay in the closed ball at every time,
including the null set where the original representative can leave it.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private abbrev metricH2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

def principalOperatorDomainBall (g : SmoothRiemannianMetric I M) (ρ : ℝ) :
    Set (metricH2 g) :=
  {T | ‖T‖ ≤ ρ}

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem principalOperatorDomainBall_zero (g : SmoothRiemannianMetric I M)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : metricH2 g) ∈
      principalOperatorDomainBall g ρ := by
  simpa only [principalOperatorDomainBall, Set.mem_ofPred_eq, norm_zero] using hρ

def timeDependentPrincipalOperator (g : SmoothRiemannianMetric I M) (s m : ℕ)
    {R : ℝ} (hR : 0 ≤ R) {T : ℝ} (f : timeL2 (metricH2 g) T) :
    ℝ → (TensorHs g 0 s ((m + 2 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 s (m : ℝ)) :=
  fun t => lowRegularityPrincipalOperator g s m
    (aeSetLift (principalOperatorDomainBall_zero g hR) f t).1

theorem timeDependentPrincipalOperator_ae_eq
    (g : SmoothRiemannianMetric I M) (s m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {T : ℝ} (f : timeL2 (metricH2 g) T)
    (hf : ∀ᵐ t ∂timeMeasure T, ‖f t‖ ≤ R) :
    timeDependentPrincipalOperator g s m hR f =ᵐ[timeMeasure T]
      fun t => lowRegularityPrincipalOperator g s m (f t) := by
  filter_upwards [aeSetLift_coe_ae (principalOperatorDomainBall_zero g hR) f hf] with t ht
  exact congrArg (lowRegularityPrincipalOperator g s m) ht

theorem exists_timeDependentPrincipalOperator_bounds
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    ∃ (ρ : ℝ) (C : ℝ≥0), 0 < ρ ∧
      ∀ {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (f : timeL2 (metricH2 g) T),
          (∀ᵐ t ∂timeMeasure T, ‖f t‖ ≤ R) →
            AEStronglyMeasurable (timeDependentPrincipalOperator g s m hR f) (timeMeasure T) ∧
            ∀ t, ‖timeDependentPrincipalOperator g s m hR f t‖ ≤ C * R := by
  obtain ⟨ρ, C, hρ, hbound, hLip⟩ := lowRegularityPrincipalOperator_bounds g s m
  refine ⟨ρ, C, hρ, ?_⟩
  intro R hR hRρ T f hf
  have hsub : principalOperatorDomainBall g R ⊆ {U : metricH2 g | ‖U‖ ≤ ρ} :=
    fun _ hU => le_trans hU hRρ
  refine ⟨(hLip.continuousOn.mono hsub).domRestrict.comp_aestronglyMeasurable
    (aeSetLift_aesm (principalOperatorDomainBall_zero g hR) f hf), fun t => ?_⟩
  have h := (aeSetLift (principalOperatorDomainBall_zero g hR) f t).2
  exact (hbound _ (hsub h)).2.trans (mul_le_mul_of_nonneg_left h C.coe_nonneg)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
