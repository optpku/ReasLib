/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.Manifold.ContMDiff.Extension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.IntegrationByParts
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.ChartInvariance
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.CompactSupport
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.Support

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace WithBoundary

lemma divergence_g_with_boundary_zero_of_eventuallyEq_zero
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hev : (X : ∀ x, TangentSpace I x) =ᶠ[𝓝 x] (0 : ∀ x, TangentSpace I x)) :
    divergenceGWithBoundary (I := I) g X x = 0 := by
  rw [divergence_g_with_boundary_congr g (Y := 0) hev, divergence_g_with_boundary_zero]

lemma support_divergence_g_with_boundary_subset
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    :
    Function.support (divergenceGWithBoundary (I := I) g X) ⊆ tsupport X := by
  intro x hx
  by_contra h
  exact hx (divergence_g_with_boundary_zero_of_eventuallyEq_zero g X
    (notMem_tsupport_iff_eventuallyEq.mp h))

lemma tsupport_divergence_g_with_boundary_subset
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    tsupport (divergenceGWithBoundary (I := I) g X) ⊆ tsupport X :=
  closure_minimal
    (support_divergence_g_with_boundary_subset
      (I := I) g X) (isClosed_tsupport _)

lemma hasCompactSupport_divergence_g_with_boundary
    (g : SmoothRiemannianMetric I M)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : HasCompactSupport X) :
    HasCompactSupport (divergenceGWithBoundary (I := I) g X) :=
  hX.mono'
    (support_divergence_g_with_boundary_subset
      (I := I) g X)

end WithBoundary

open WithBoundary

lemma divergence_g_zero_of_eventuallyEq_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {x : M}
    (hev : (X : ∀ x, TangentSpace I x) =ᶠ[𝓝 x] (0 : ∀ x, TangentSpace I x)) :
    divergenceG (I := I) g X x = 0 := by
  rw [← divergence_g_with_boundary_eq_divergence_g]
  exact divergence_g_with_boundary_zero_of_eventuallyEq_zero g X hev

lemma support_divergence_g_subset [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Function.support (divergenceG (I := I) g X) ⊆ tsupport X := by
  rw [← divergence_g_with_boundary_eq_divergence_g]
  exact support_divergence_g_with_boundary_subset g X

lemma tsupport_divergence_g_subset [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    tsupport (divergenceG (I := I) g X) ⊆ tsupport X :=
  closure_minimal (support_divergence_g_subset (I := I) g X) (isClosed_tsupport _)

lemma hasCompactSupport_divergence_g [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hX : HasCompactSupport X) :
    HasCompactSupport (divergenceG (I := I) g X) :=
  hX.mono' (support_divergence_g_subset (I := I) g X)

omit [Module.Finite ℝ E] in
lemma tangentSectionAction_zero_of_X_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f : M → ℝ) {x : M} (hx : X x = (0 : TangentSpace I x)) :
    tangentSectionAction (I := I) X f x = 0 := by
  change (mfderiv I 𝓘(ℝ, ℝ) f x) (X x) = 0
  rw [hx, ContinuousLinearMap.map_zero]

omit [Module.Finite ℝ E] in
lemma support_tangentSectionAction_subset
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : M → ℝ) :
    Function.support (tangentSectionAction (I := I) X f) ⊆
      Function.support (X : ∀ x, TangentSpace I x) := by
  intro x hx
  by_contra hne
  have hX0 : X x = (0 : TangentSpace I x) :=
    Function.notMem_support.mp hne
  exact hx (tangentSectionAction_zero_of_X_zero (I := I) X f hX0)

omit [Module.Finite ℝ E] in
lemma tsupport_tangentSectionAction_subset
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : M → ℝ) :
    tsupport (tangentSectionAction (I := I) X f) ⊆ tsupport X :=
  closure_minimal
    ((support_tangentSectionAction_subset (I := I) X f).trans
      (subset_tsupport (X : ∀ x, TangentSpace I x))) (isClosed_tsupport _)

omit [Module.Finite ℝ E] in
lemma hasCompactSupport_tangentSectionAction
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯} (hX : HasCompactSupport X)
    (f : M → ℝ) :
    HasCompactSupport (tangentSectionAction (I := I) X f) :=
  hX.mono' ((support_tangentSectionAction_subset (I := I) X f).trans
    (subset_tsupport (X : ∀ x, TangentSpace I x)))

@[deprecated_arg hf_cs _hf_cs (since := "2026-12-15")]
theorem _root_.DifferentialGeometry.Integral.Measure.integrable_riemannianVolumeMeasure_and_integral_eq_chartLocalMeasure
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ}
    (hf : Integrable f (chartLocalMeasure (I := I) g α))
    (_hf_cs : HasCompactSupport f)
    (hf_supp : tsupport f ⊆ (chartAt H α).source) :
    Integrable f (riemannianVolumeMeasure (I := I) (M := M) g) ∧
      ∫ x, f x ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, f x ∂(chartLocalMeasure (I := I) g α) := by
  have hs : ∀ x, x ∉ (chartAt H α).source → f x = 0 :=
    fun _ hx => image_eq_zero_of_notMem_tsupport (fun hy => hx (hf_supp hy))
  exact ⟨(integrable_riemannianVolumeMeasure_iff_of_support g α hs).mpr hf,
    integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_support g α hs⟩

/-- A compactly supported vector field only sees the germ of the test function
along its support. Extend this germ with compact support and use the test
function version of integration by parts. -/
theorem WithBoundary.integral_divergence_mul_eq_neg_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport X) (hX_int : tsupport X ⊆ I.interior M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∫ x, divergenceGWithBoundary g X x * f x ∂riemannianVolumeMeasure I M g =
      -∫ x, tangentSectionAction X f x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨φ, hφ, hcφ, hsφ, he⟩ := hf.contMDiffOn.exists_compactSupport_extension hX
    (I.isOpen_interior (n := ∞) (by simp)) hX_int
  have hdiv : (fun x => divergenceGWithBoundary g X x * f x) = fun x => divergenceGWithBoundary g X x * φ x := by
    funext x
    by_cases hx : x ∈ tsupport X
    · rw [(he.filter_mono (nhds_le_nhdsSet hx)).eq_of_nhds]
    · rw [image_eq_zero_of_notMem_tsupport (fun hy => hx (tsupport_divergence_g_with_boundary_subset g X hy)),
        zero_mul, zero_mul]
  have hact : tangentSectionAction X f = tangentSectionAction X φ := by
    funext x
    by_cases hx : x ∈ tsupport X
    · unfold tangentSectionAction
      rw [(he.filter_mono (nhds_le_nhdsSet hx)).mfderiv_eq]
      rfl
    · have hx' := image_eq_zero_of_notMem_tsupport hx
      rw [tangentSectionAction_zero_of_X_zero X _ hx', tangentSectionAction_zero_of_X_zero X _ hx']
  rw [hdiv, hact, WithBoundary.integral_divergence_mul_eq_neg_of_testFunction g X hφ hcφ hsφ]

theorem integral_divergence_mul_eq_neg_of_hasCompactSupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport X) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∫ x, divergenceG g X x * f x ∂riemannianVolumeMeasure I M g =
      -∫ x, tangentSectionAction X f x ∂riemannianVolumeMeasure I M g := by
  rw [← divergence_g_with_boundary_eq_divergence_g]
  exact WithBoundary.integral_divergence_mul_eq_neg_of_hasCompactSupport g X hX
    (by simp [I.interior_eq_univ]) hf

theorem integral_divergence_eq_zero_of_hasCompactSupport
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport X) :
    ∫ x, divergenceG (I := I) g X x ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  simpa only [mul_one, tangentSectionAction_const, integral_zero, neg_zero] using
    integral_divergence_mul_eq_neg_of_hasCompactSupport g X hX (f := fun _ => 1) contMDiff_const

end DivergenceTheorem
end Integral
end DifferentialGeometry
