/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ParametricSmoothness
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Smoothness.Parametric
import ReasLib.Geometry.DifferentialGeometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness

open DifferentialGeometry.TensorMetric (tensorInnerPointwise)

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Manifold MeasureTheory Set Filter Bundle DifferentialGeometry.Tensor0SBundle intervalIntegral
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E)
        (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem inner_pathIntegralCoeffField_data
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (Φ : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g 0 2 S Φ) :
    (Inner.inner ℝ V
          (pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint) =
        ∫ t in (0 : ℝ)..1, Inner.inner ℝ V (Φ t)) ∧
      IntervalIntegrable (fun t : ℝ => Inner.inner ℝ V (Φ t))
        volume 0 1 := by
  classical
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace ℝ := borel ℝ
  let : BorelSpace ℝ := ⟨rfl⟩
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  let Ξ := pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint
  let F : ℝ → M → ℝ := fun t x =>
    tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (V.toFun x) ((Φ t).toFun x)
  have hIcc : Set.Icc (0 : ℝ) 1 ⊆ S := by
    rw [← Set.uIcc_of_le (zero_le_one (α := ℝ))]
    exact hSI
  have hswapCont : Continuous (fun p : ℝ × M => (p.2, p.1)) := by
    fun_prop
  have hdom : (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) ⊆
      (fun p : ℝ × M => (p.2, p.1)) ⁻¹' ((Set.univ : Set M) ×ˢ S) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact ⟨Set.mem_univ _, hIcc ht⟩
  have hΦ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) p.2
        ((Φ p.1).toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    refine (hjoint.continuousOn.comp hswapCont.continuousOn hdom).congr ?_
    rintro ⟨t, x⟩ -
    rfl
  have hV : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun z : M => TensorRSSpace 0 2 I z) p.2
        (V.toSection p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    exact (V.toSection.contMDiff.continuous.comp continuous_snd).continuousOn
  have hinnerMap : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk'
        (TensorRSModel 0 2 ℝ E →L[ℝ] TensorRSModel 0 2 ℝ E →L[ℝ] ℝ)
        (E := fun x : M =>
          TensorRSSpace 0 2 I x →L[ℝ] TensorRSSpace 0 2 I x →L[ℝ] ℝ)
        p.2
        (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.2))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    ((DifferentialGeometry.Analysis.Parabolic.TensorSpectral.tensorRSRiemannianInnerCLM_continuous
      (I := I) (M := M) g 0 2).comp continuous_snd).continuousOn
  have happ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
        (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
          (I := I) (M := M) g 0 2 p.2
          (V.toSection p.2) ((Φ p.1).toSection p.2)))
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    ContinuousOn.clm_bundle_apply₂
      (F₁ := TensorRSModel 0 2 ℝ E) (F₂ := TensorRSModel 0 2 ℝ E)
      (F₃ := ℝ) (b := fun p : ℝ × M => p.2) hinnerMap hV hΦ
  have hFcont : ContinuousOn (Function.uncurry F)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    have hscalar : ContinuousOn
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
            (I := I) (M := M) g 0 2 p.2
            (V.toSection p.2) ((Φ p.1).toSection p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
      intro p hp
      have hp2 := ((FiberBundle.continuousWithinAt_totalSpace ℝ
        (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
          (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM
            (I := I) (M := M) g 0 2 p.2
            (V.toSection p.2) ((Φ p.1).toSection p.2)))).mp (happ p hp)).2
      exact hp2
    refine hscalar.congr ?_
    rintro ⟨t, x⟩ -
    simp only [F, Function.uncurry_apply_pair, SmoothCcTensor.toFun_apply]
    rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.tensorRSRiemannianInnerCLM_apply]
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨Cb, hCb⟩ := (hcompact.image_of_continuousOn hFcont.norm).bddAbove
  have huIoc : Set.uIoc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) 1 :=
    Set.uIoc_of_le (by norm_num)
  have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    constructor
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      huIoc, Real.volume_Ioc]
    simp
  have hprodEq :
      (volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ =
        (volume.prod μ).restrict
          (Set.uIoc (0 : ℝ) 1 ×ˢ (Set.univ : Set M)) := by
    conv_lhs => rw [← Measure.restrict_univ (μ := μ)]
    rw [Measure.prod_restrict]
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ) := by
    rw [hprodEq]
    refine ContinuousOn.aestronglyMeasurable ?_
      (measurableSet_uIoc.prod MeasurableSet.univ)
    exact hFcont.mono
      (Set.prod_mono (huIoc ▸ Set.Ioc_subset_Icc_self) (subset_refl _))
  have hint : Integrable (Function.uncurry F)
      ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod μ) := by
    refine Integrable.of_mem_Icc (-Cb) Cb hmeas.aemeasurable ?_
    rw [hprodEq]
    have hae : ∀ᵐ p ∂((volume.prod μ).restrict
        (Set.uIoc (0 : ℝ) 1 ×ˢ (Set.univ : Set M))),
        p ∈ Set.uIoc (0 : ℝ) 1 ×ˢ (Set.univ : Set M) :=
      ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)
    filter_upwards [hae] with p hp
    have hmem : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set M) :=
      ⟨(huIoc ▸ Set.Ioc_subset_Icc_self) hp.1, hp.2⟩
    have hb := hCb (Set.mem_image_of_mem _ hmem)
    rw [Real.norm_eq_abs] at hb
    exact ⟨neg_le_of_abs_le hb, le_trans (le_abs_self _) hb⟩
  have hperx : ∀ x : M,
      tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (V.toFun x) (Ξ.toFun x) =
        ∫ t in (0 : ℝ)..1, F t x := by
    intro x
    have hcontΦ := jointContMDiff_toModel_continuous_slice
      (I := I) g 0 2 Φ S hjoint x
    have hΦInt : IntervalIntegrable
        (fun t : ℝ => TensorRSSpace.toModel ((Φ t).toSection x)) volume 0 1 :=
      (hcontΦ.mono hSI).intervalIntegrable
    let LV : TensorRSModel 0 2 ℝ E →L[ℝ] ℝ :=
      DifferentialGeometry.Tensor.TensorRSRiemannianBundle.innerModelCLMRS
        (I := I) (M := M) g 0 2 x (V.toFun x)
    change LV (TensorRSSpace.toModel (Ξ.toSection x)) = _
    rw [show Ξ = pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint from rfl]
    rw [pathIntegralCoeffField_toModel]
    rw [← ContinuousLinearMap.intervalIntegral_comp_comm LV hΦInt]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [F]
    rw [DifferentialGeometry.Tensor.TensorRSRiemannianBundle.innerModelCLMRS_apply]
    rfl
  have hleft : Inner.inner ℝ V Ξ =
      ∫ x, (∫ t in (0 : ℝ)..1, F t x) ∂μ := by
    rw [SmoothCcTensor.inner_def]
    unfold tensorL2Inner
    exact MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall hperx)
  have hswap :
      (∫ x, (∫ t in (0 : ℝ)..1, F t x) ∂μ) =
        ∫ t in (0 : ℝ)..1, ∫ x, F t x ∂μ :=
    (MeasureTheory.intervalIntegral_integral_swap (μ := μ) (f := F) hint).symm
  have hright : ∀ t : ℝ, Inner.inner ℝ V (Φ t) = ∫ x, F t x ∂μ := by
    intro t
    rw [SmoothCcTensor.inner_def]
    rfl
  have heq : Inner.inner ℝ V
        (pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint) =
      ∫ t in (0 : ℝ)..1, Inner.inner ℝ V (Φ t) := by
    rw [show pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint = Ξ from rfl]
    rw [hleft, hswap]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    exact (hright t).symm
  have hpr := hint.integral_prod_left
  change Integrable (fun t : ℝ => ∫ x, F t x ∂μ)
    (volume.restrict (Set.uIoc (0 : ℝ) 1)) at hpr
  have hfun : (fun t : ℝ => ∫ x, F t x ∂μ) =
      fun t : ℝ => Inner.inner ℝ V (Φ t) := by
    funext t
    exact (hright t).symm
  rw [hfun] at hpr
  have hintInner : IntervalIntegrable
      (fun t : ℝ => Inner.inner ℝ V (Φ t)) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact hpr
  exact ⟨heq, hintInner⟩

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem inner_pathIntegralCoeffField_eq_intervalIntegral
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (Φ : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g 0 2 S Φ) :
    Inner.inner ℝ V
        (pathIntegralCoeffField (I := I) (M := M) g 0 2 Φ S hS hSI hjoint) =
      ∫ t in (0 : ℝ)..1, Inner.inner ℝ V (Φ t) :=
  (inner_pathIntegralCoeffField_data (I := I) (M := M)
    g V Φ S hS hSI hjoint).1

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem intervalIntegrable_inner_of_jointContMDiffOn
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (Φ : ℝ → SmoothCcTensor g 0 2)
    (S : Set ℝ) (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g 0 2 S Φ) :
    IntervalIntegrable (fun t : ℝ => Inner.inner ℝ V (Φ t))
      volume 0 1 :=
  (inner_pathIntegralCoeffField_data (I := I) (M := M)
    g V Φ S hS hSI hjoint).2

end DifferentialGeometry.Integral.L2

end
