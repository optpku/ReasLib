/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Density

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
protected lemma Internal.contDiff_of_contDiffOn_zero_off_closed
    {P : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    {U K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hP : ContDiffOn ℝ ∞ P U)
    (hzero : ∀ y, y ∉ K → P y = 0) :
    ContDiff ℝ ∞ P := by
  apply hP.contDiff_of_tsupport_subset hU
  refine (closure_minimal ?_ hK).trans hKU
  exact fun x hx => Classical.byContradiction fun ho => hx (hzero x ho)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma _root_.DifferentialGeometry.Analysis.Parabolic.TensorSpectral.euclidPartial_zero_off_tsupport
    {u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (l : Fin (Module.finrank ℝ E))
    {y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hy : y ∉ tsupport u) :
    euclidPartial (E := E) l u y = 0 := by
  rw [euclidPartial_def, fderiv_of_notMem_tsupport ℝ hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
protected lemma Internal.contDiff_of_contDiffOn_chartTarget_of_tsupport
    (α : M)
    {g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ g :=
  hg.contDiff_of_tsupport_subset (chartTargetEuclid_isOpen (I := I) α) hg_tsub

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma contDiff_coeff_mul_test
    (α : M)
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ (fun y => f y * g y) := by
  refine Internal.contDiff_of_contDiffOn_zero_off_closed (E := E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (isClosed_tsupport g) hg_tsub (hf.mul hg) ?_
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
private lemma contDiff_coeff_mul_partial_test
    (α : M) (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ (fun y => f y * euclidPartial (E := E) l g y) := by
  refine Internal.contDiff_of_contDiffOn_zero_off_closed (E := E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (isClosed_tsupport g) hg_tsub
    (hf.mul (euclidPartial_contDiffOn_chartTarget (I := I) (M := M) α l hg)) ?_
  intro y hy
  rw [Analysis.Parabolic.TensorSpectral.euclidPartial_zero_off_tsupport (E := E) l hy, mul_zero]

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
lemma contDiff_partial_coeff_mul_test
    (α : M) (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ContDiff ℝ ∞ (fun y => euclidPartial (E := E) l f y * g y) := by
  refine Internal.contDiff_of_contDiffOn_zero_off_closed (E := E)
    (chartTargetEuclid_isOpen (I := I) (M := M) α)
    (isClosed_tsupport g) hg_tsub
    ((euclidPartial_contDiffOn_chartTarget (I := I) (M := M) α l hf).mul hg) ?_
  intro y hy
  rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma hasCompactSupport_mul_chartTest
    {h φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hφ_cs : HasCompactSupport φ) :
    HasCompactSupport (fun y => h y * φ y) :=
  hφ_cs.mul_left

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma hasCompactSupport_coeff_mul_partial_test
    (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hg_support : HasCompactSupport g) :
    HasCompactSupport (fun y => f y * euclidPartial (E := E) l g y) := by
  classical
  have hpartial_support : HasCompactSupport (euclidPartial (E := E) l g) := by
    refine HasCompactSupport.of_support_subset_isCompact hg_support ?_
    intro y hy
    rw [Function.mem_support] at hy
    by_contra hy'
    exact hy (Analysis.Parabolic.TensorSpectral.euclidPartial_zero_off_tsupport (E := E) l hy')
  exact hpartial_support.mul_left

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma hasCompactSupport_partial_coeff_mul_test
    (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hg_support : HasCompactSupport g) :
    HasCompactSupport (fun y => euclidPartial (E := E) l f y * g y) :=
  hg_support.mul_left

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] in
theorem chartTarget_integral_byParts
    (α : M) (l : Fin (Module.finrank ℝ E))
    {f g : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (chartTargetEuclid (I := I) (M := M) α))
    (hg : ContDiffOn ℝ ∞ g (chartTargetEuclid (I := I) (M := M) α))
    (hg_support : HasCompactSupport g)
    (hg_tsub : tsupport g ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∫ y in chartTargetEuclid (I := I) (M := M) α,
        f y * euclidPartial (E := E) l g y
        ∂(MeasureTheory.Measure.map
            (toEuclidean : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (modelHaar (E := E))) =
      -∫ y in chartTargetEuclid (I := I) (M := M) α,
          euclidPartial (E := E) l f y * g y
          ∂(MeasureTheory.Measure.map
              (toEuclidean : E → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (modelHaar (E := E))) := by
  classical
  have hU : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  rw [DifferentialGeometry.Integral.Measure.map_toEuclidean_modelHaar_eq_volume
    (E := E)]
  have hg_global : ContDiff ℝ ∞ g :=
    Internal.contDiff_of_contDiffOn_chartTarget_of_tsupport (I := I) (M := M) α hg hg_tsub
  have hcontDiff_fg : ContDiff ℝ ∞ (fun y => f y * g y) :=
    contDiff_coeff_mul_test (I := I) (M := M) α hf hg hg_tsub
  have hcontDiff_f_dg :
      ContDiff ℝ ∞ (fun y => f y * euclidPartial (E := E) l g y) :=
    contDiff_coeff_mul_partial_test (I := I) (M := M) α l hf hg hg_tsub
  have hcontDiff_df_g :
      ContDiff ℝ ∞ (fun y => euclidPartial (E := E) l f y * g y) :=
    contDiff_partial_coeff_mul_test (I := I) (M := M) α l hf hg hg_tsub
  have hsupp_fg : HasCompactSupport (fun y => f y * g y) :=
    hasCompactSupport_mul_chartTest (E := E) hg_support
  have hsupp_f_dg :
      HasCompactSupport (fun y => f y * euclidPartial (E := E) l g y) :=
    hasCompactSupport_coeff_mul_partial_test (E := E) l hg_support
  have hsupp_df_g :
      HasCompactSupport (fun y => euclidPartial (E := E) l f y * g y) :=
    hasCompactSupport_partial_coeff_mul_test (E := E) l hg_support
  have hint_df_g :
      Integrable (fun x =>
          fderiv ℝ f x (EuclideanSpace.single l 1) * g x) volume := by
    have hcont :
        Continuous (fun x =>
          fderiv ℝ f x (EuclideanSpace.single l 1) * g x) := by
      have := hcontDiff_df_g.continuous
      simpa only [euclidPartial_def] using this
    have hsupp :
        HasCompactSupport (fun x =>
          fderiv ℝ f x (EuclideanSpace.single l 1) * g x) := by
      have := hsupp_df_g
      simpa only [euclidPartial_def] using this
    exact hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  have hint_f_dg :
      Integrable (fun x =>
          f x * fderiv ℝ g x (EuclideanSpace.single l 1)) volume := by
    have hcont :
        Continuous (fun x =>
          f x * fderiv ℝ g x (EuclideanSpace.single l 1)) := by
      have := hcontDiff_f_dg.continuous
      simpa only [euclidPartial_def] using this
    have hsupp :
        HasCompactSupport (fun x =>
          f x * fderiv ℝ g x (EuclideanSpace.single l 1)) := by
      have := hsupp_f_dg
      simpa only [euclidPartial_def] using this
    exact hcont.integrable_of_hasCompactSupport (μ := volume) hsupp
  have hint_fg : Integrable (fun x => f x * g x) volume :=
    (hcontDiff_fg.continuous).integrable_of_hasCompactSupport (μ := volume)
      hsupp_fg
  have hf_diff : ∀ x ∈ tsupport g, DifferentiableAt ℝ f x := by
    intro x hx
    exact (hf.contDiffAt (hU.mem_nhds (hg_tsub hx))).differentiableAt (by simp)
  have hg_diff : ∀ x ∈ tsupport f, DifferentiableAt ℝ g x :=
    fun x _ => hg_global.differentiable (by simp) x
  have hIBP :
      ∫ x, f x * fderiv ℝ g x (EuclideanSpace.single l 1) ∂volume =
        -∫ x, fderiv ℝ f x (EuclideanSpace.single l 1) * g x ∂volume :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := EuclideanSpace.single l 1)
      hint_df_g hint_f_dg hint_fg hf_diff hg_diff
  have hzero_f_dg : ∀ y, y ∉ chartTargetEuclid (I := I) (M := M) α →
      f y * fderiv ℝ g y (EuclideanSpace.single l 1) = 0 := by
    intro y hy
    have hy' : y ∉ tsupport g := fun hyg => hy (hg_tsub hyg)
    have := Analysis.Parabolic.TensorSpectral.euclidPartial_zero_off_tsupport (E := E) l hy'
    rw [euclidPartial_def] at this
    rw [this, mul_zero]
  have hzero_df_g : ∀ y, y ∉ chartTargetEuclid (I := I) (M := M) α →
      fderiv ℝ f y (EuclideanSpace.single l 1) * g y = 0 := by
    intro y hy
    have hy' : y ∉ tsupport g := fun hyg => hy (hg_tsub hyg)
    rw [image_eq_zero_of_notMem_tsupport hy', mul_zero]
  simp only [euclidPartial_def]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_f_dg,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero_df_g]
  exact hIBP

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
