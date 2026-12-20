/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.IntegrationByParts
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.ChartInvariance
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Family.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Compactness.LocallyFinite


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

lemma chartLocalMeasure_integral_eq_of_support_in_overlap
    (g : SmoothRiemannianMetric I M) (x₀ x₁ : M)
    (f : M → ℝ)
    (hsupp : ∀ x, x ∉ (chartAt H x₀).source ∩ (chartAt H x₁).source → f x = 0) :
    ∫ x, f x ∂(chartLocalMeasure (I := I) g x₀) =
      ∫ x, f x ∂(chartLocalMeasure (I := I) g x₁) := by
  exact integral_chartLocalMeasure_eq_of_support_in_overlap g x₀ x₁ hsupp

lemma pouFinset_for_compactSet
    [T2Space M] [SigmaCompactSpace M]
    {K : Set M} (hK : IsCompact K) :
    {α : M | (tsupport ((chartAtlasPOU I M) α) ∩ K).Nonempty}.Finite := by
  have hLF : LocallyFinite (fun α : M => tsupport ((chartAtlasPOU I M) α)) :=
    (chartAtlasPOU I M).locallyFinite.closure
  exact hLF.finite_nonempty_inter_compact hK

@[deprecated_arg hf_cont _hf_cont (since := "2026-12-15")]
theorem integral_riemannianVolumeMeasure_eq_chartLocal_of_support_in_chart
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (α₀ : M)
    {f : M → ℝ} (_hf_cont : Continuous f)
    (hf_support : tsupport f ⊆ (chartAt H α₀).source) :
    ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, f x ∂(chartLocalMeasure (I := I) g α₀) := by
  exact integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_support g α₀ fun _ hx =>
    image_eq_zero_of_notMem_tsupport (fun hy => hx (hf_support hy))

open WithBoundary

/-- Integration by parts for a smooth test function. The vector field may have
noncompact support. Only the charts meeting the support of the test enter. -/
theorem WithBoundary.integral_divergence_mul_eq_neg_of_testFunction
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ I.interior M) :
    ∫ x, divergenceGWithBoundary g X x * f x ∂riemannianVolumeMeasure I M g =
      -∫ x, tangentSectionAction X f x ∂riemannianVolumeMeasure I M g := by
  classical
  let ρ := chartAtlasPOU I M
  let S := (pouFinset_for_compactSet (I := I) (M := M) hc).toFinset
  let φ : M → M → ℝ := fun α => f * (ρ α : M → ℝ)
  have hφ (α : M) : ContMDiff I 𝓘(ℝ) ∞ (φ α) := hf.mul (ρ α).contMDiff
  have hcφ (α : M) : HasCompactSupport (φ α) := hc.mul_right
  have hsφ (α : M) : tsupport (φ α) ⊆ (chartAt H α).source :=
    tsupport_mul_subset_right.trans (chartAtlasPOU_isSubordinate I M α)
  have hsum : ∑ α ∈ S, φ α = f := by
    funext x
    simp only [Finset.sum_apply, φ, Pi.mul_apply, ← Finset.mul_sum]
    by_cases hx : x ∈ tsupport f
    · have hsub : ρ.finsupport x ⊆ S := by
        intro α hα
        exact (Set.Finite.mem_toFinset _).mpr
          ⟨x, subset_tsupport _ ((ρ.mem_finsupport x).mp hα), hx⟩
      rw [ρ.sum_finsupport' x (Set.mem_univ x) hsub, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  let μ := riemannianVolumeMeasure I M g
  have : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have ibp (α : M) (_ : α ∈ S) :
      ∫ x, divergenceGWithBoundary g X x * φ α x ∂μ = -∫ x, tangentSectionAction X (φ α) x ∂μ := by
    have h₁ : ∀ x, x ∉ (chartAt H α).source → divergenceGWithBoundary g X x * φ α x = 0 := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (hsφ α hy)), mul_zero]
    have h₂ : ∀ x, x ∉ (chartAt H α).source → tangentSectionAction X (φ α) x = 0 :=
      fun _ hx => image_eq_zero_of_notMem_tsupport fun hy =>
        hx (hsφ α (tsupport_tangentSectionAction_subset_right X (φ α) hy))
    rw [integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_support g α h₁,
      integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_support g α h₂,
      ← chart_local_ibp_within g α X (hφ α) (hcφ α) (hsφ α)
        (tsupport_mul_subset_left.trans hs)]
    exact integral_congr_ae ((ae_chartLocalMeasure_mem_source g α).mono fun x hx => by
      simp only [voss_weyl_divergence_with_boundary_formula g α X hx])
  have hd (α : M) (_ : α ∈ S) : Integrable (fun x => divergenceGWithBoundary g X x * φ α x) μ :=
    ((divergence_g_with_boundary_contMDiff g X).continuous.mul (hφ α).continuous).integrable_of_hasCompactSupport
      (hcφ α).mul_left
  have ha (α : M) (_ : α ∈ S) : Integrable (tangentSectionAction X (φ α)) μ :=
    (tangentSectionAction_contMDiff X (hφ α)).continuous.integrable_of_hasCompactSupport
      ((hcφ α).mono' ((subset_tsupport _).trans (tsupport_tangentSectionAction_subset_right X _)))
  have hdiv : (fun x => ∑ α ∈ S, divergenceGWithBoundary g X x * φ α x) =
      fun x => divergenceGWithBoundary g X x * f x := by
    funext x
    rw [← Finset.mul_sum, ← Finset.sum_apply, hsum]
  have hact : (fun x => ∑ α ∈ S, tangentSectionAction X (φ α) x) = tangentSectionAction X f := by
    funext x
    rw [← tangentSectionAction_finset_sum X S φ x
      (fun α _ => (hφ α).mdifferentiable (by simp) x), hsum]
  rw [← hdiv, ← hact, integral_finsetSum S hd, integral_finsetSum S ha,
    Finset.sum_congr rfl ibp, Finset.sum_neg_distrib]

theorem integral_divergence_mul_eq_neg_of_testFunction
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∫ x, divergenceG g X x * f x ∂riemannianVolumeMeasure I M g =
      -∫ x, tangentSectionAction X f x ∂riemannianVolumeMeasure I M g := by
  rw [← divergence_g_with_boundary_eq_divergence_g]
  exact WithBoundary.integral_divergence_mul_eq_neg_of_testFunction g X hf hc
    (by simp [I.interior_eq_univ])

theorem integral_divergence_eq_zero_of_compact
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∫ x, divergenceG (I := I) g X x ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  simpa only [mul_one, tangentSectionAction_const, integral_zero, neg_zero] using
    integral_divergence_mul_eq_neg_of_testFunction g X (f := fun _ => 1)
      contMDiff_const (HasCompactSupport.of_compactSpace _)

end DivergenceTheorem
end Integral
end DifferentialGeometry
