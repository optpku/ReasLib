/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.CurvatureCoefficientDifferenceJetTower.Grid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.PassZero

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg
  riemannianFiberNormSq_sum_le_card_mul riemannianFiberNormSq_zero tensorInnerPointwise_smul_left
  tensorInnerPointwise_smul_right)

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
  (gFibreOpBound ccTensorBilinSymm ccTensorBilin ccTensorBilin_apply ccTensorModel
    ccTensorMultilinear ccTensorBilinSymm_contMDiff ccTensorBilinSymm_apply ccTensorBilinSymm_symm)
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

namespace CurvatureCoefficientDifferenceJetTower
end CurvatureCoefficientDifferenceJetTower

open CurvatureCoefficientDifferenceJetTower

section RiemannLoweredDifference

def riemannLoweredCovec (gm gc : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 4 I x :=
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I x) ℝ from
    { toFun := fun m =>
        gm.inner x (riemannOp (LeviCivita (I := I) gc) x (m 0) (m 2) (m 3)) (m 1)
      map_update_add' := by
        have h01 : (0 : Fin 4) ≠ 1 := by decide
        have h02 : (0 : Fin 4) ≠ 2 := by decide
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have h30 : (3 : Fin 4) ≠ 0 := by decide
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        intro _ m i a a'
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
            not_false_eq_true, map_add, add_apply]
      map_update_smul' := by
        have h01 : (0 : Fin 4) ≠ 1 := by decide
        have h02 : (0 : Fin 4) ≠ 2 := by decide
        have h03 : (0 : Fin 4) ≠ 3 := by decide
        have h10 : (1 : Fin 4) ≠ 0 := by decide
        have h12 : (1 : Fin 4) ≠ 2 := by decide
        have h13 : (1 : Fin 4) ≠ 3 := by decide
        have h20 : (2 : Fin 4) ≠ 0 := by decide
        have h21 : (2 : Fin 4) ≠ 1 := by decide
        have h23 : (2 : Fin 4) ≠ 3 := by decide
        have h30 : (3 : Fin 4) ≠ 0 := by decide
        have h31 : (3 : Fin 4) ≠ 1 := by decide
        have h32 : (3 : Fin 4) ≠ 2 := by decide
        intro _ m i c a
        fin_cases i <;>
          simp only [Fin.reduceFinMk, Fin.isValue, Function.update_self, ne_eq,
            Function.update_of_ne, h01, h02, h03, h10, h12, h13, h20, h21, h23, h30, h31, h32,
            not_false_eq_true, map_smul, smul_apply]
      cont := by
        have hR : Continuous (fun m : Fin 4 → TangentSpace I x =>
            riemannOp (LeviCivita (I := I) gc) x (m 0) (m 2) (m 3)) :=
          (((riemannOp (LeviCivita (I := I) gc) x).continuous.comp
            (continuous_apply 0)).clm_apply (continuous_apply 2)).clm_apply (continuous_apply 3)
        exact ((gm.inner x).continuous.comp hR).clm_apply (continuous_apply 1) }
    : Tensor0SSpace 4 I x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] lemma riemannLoweredCovec_apply (gm gc : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 4 → TangentSpace I x) :
    riemannLoweredCovec (I := I) gm gc x m =
      gm.inner x (riemannOp (LeviCivita (I := I) gc) x (m 0) (m 2) (m 3)) (m 1) := rfl

namespace CurvatureCoefficientDifferenceJetTower

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
lemma riemannLoweredScalar_global (gm gc : SmoothRiemannianMetric I M)
    {Y W p q : Π b : M, TangentSpace I b}
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W))
    (hp : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% p))
    (hq : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% q)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x : M => gm.inner x
        (riemannOp (LeviCivita (I := I) gc) x (Y x) (p x) (q x)) (W x)) := by
  classical
  have hRsec : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (fun b : M => riemannSec (LeviCivita (I := I) gc) Y p q b)) :=
    riemannSec_contMDiff (cov := LeviCivita (I := I) gc) hY hp hq
  have hcongr : (fun x : M => gm.inner x
        (riemannOp (LeviCivita (I := I) gc) x (Y x) (p x) (q x)) (W x)) =
      (fun x : M => gm.inner x (riemannSec (LeviCivita (I := I) gc) Y p q x) (W x)) := by
    funext x
    rw [riemannOp_apply_smooth (cov := LeviCivita (I := I) gc) hY hp hq]
  rw [hcongr]
  exact contMDiff_g_inner_of_smooth_sections (I := I) gm
    ⟨fun b => riemannSec (LeviCivita (I := I) gc) Y p q b, hRsec⟩ ⟨fun b => W b, hW⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
lemma riemannLoweredScalar_contMDiffAt (gm gc : SmoothRiemannianMetric I M)
    (V0 V1 V2 V3 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x₀ : M) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        gm.inner x (riemannOp (LeviCivita (I := I) gc) x (V0 x) (V2 x) (V3 x)) (V1 x)) x₀ := by
  have hglob := riemannLoweredScalar_global (I := I) (M := M) gm gc
    (Y := fun b => V0 b) (W := fun b => V1 b) (p := fun b => V2 b) (q := fun b => V3 b)
    V0.contMDiff V1.contMDiff V2.contMDiff V3.contMDiff
  exact hglob.contMDiffAt

end CurvatureCoefficientDifferenceJetTower

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
theorem riemannLoweredCovec_section_contMDiff (gm gc : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) x (riemannLoweredCovec (I := I) gm gc x)) := by
  classical
  let := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (riemannLoweredCovec (I := I) gm gc x :
        Bundle.continuousMultilinearMap ℝ 4 E (TangentSpace I) x))).mpr ?_
  intro σ x₀
  set b := Module.finBasis ℝ E with hb
  set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => gm.inner x
        (riemannOp (LeviCivita (I := I) gc) x (Y (σ 0) x) (Y (σ 2) x) (Y (σ 3) x))
        (Y (σ 1) x)) x₀ :=
    riemannLoweredScalar_contMDiffAt (I := I) gm gc (Y (σ 0)) (Y (σ 1)) (Y (σ 2)) (Y (σ 3)) x₀
  refine hscalar.congr_of_eventuallyEq ?_
  have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
  filter_upwards [h_base₁, hY] with x hx₁ hYx
  rw [continuousMultilinearMap_basis_repr]
  have hframeEq : ∀ k : Fin 4, e₁.symmL ℝ x (b (σ k)) = (Y (σ k)) x := by
    intro k
    rw [hYx (σ k), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    exact e₁.symmL_apply hx₁ (b (σ k))
  change gm.inner x (riemannOp (LeviCivita (I := I) gc) x
      (e₁.symmL ℝ x (b (σ 0))) (e₁.symmL ℝ x (b (σ 2))) (e₁.symmL ℝ x (b (σ 3))))
      (e₁.symmL ℝ x (b (σ 1))) = _
  rw [hframeEq 0, hframeEq 1, hframeEq 2, hframeEq 3]

def riemannLoweredField (gm gc : SmoothRiemannianMetric I M) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  letI := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  ⟨fun x => riemannLoweredCovec (I := I) gm gc x,
    riemannLoweredCovec_section_contMDiff (I := I) gm gc⟩

def riemannLoweredCc (g₀ gm gc : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 0 4 where
  toSection :=
    MixedSection.fromMultilinearSection (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ (riemannLoweredField (I := I) gm gc)
  hasCompactSupport := HasCompactSupport.of_compactSpace _

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma riemannLoweredCc_unitModel (g₀ gm gc : SmoothRiemannianMetric I M) (x : M) :
    unitModel (I := I) (M := M) g₀ 4 (riemannLoweredCc (I := I) (M := M) g₀ gm gc) x =
      Tensor0SSpace.toModel (riemannLoweredCovec (I := I) gm gc x) := by
  rw [unitModel]
  rw [show (riemannLoweredCc (I := I) (M := M) g₀ gm gc).toSection x
        (unitTensor (I := I) (M := M) x) =
      (MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight
          (riemannLoweredField (I := I) gm gc x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      from rfl]
  rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma riemannLoweredCc_unitModel_apply (g₀ gm gc : SmoothRiemannianMetric I M) (x : M)
    (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4 (riemannLoweredCc (I := I) (M := M) g₀ gm gc) x m =
      gm.inner x (riemannOp (LeviCivita (I := I) gc) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) := by
  rw [riemannLoweredCc_unitModel]
  rfl

def riemannLoweredBackgroundDifference (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 0 4 :=
  riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁ - riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma riemannLoweredBackgroundDifference_unitModel_apply
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (m : Fin 4 → E) :
    unitModel (I := I) (M := M) g₀ 4
        (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x m =
      g₀.inner x (riemannOp (LeviCivita (I := I) g₁) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) -
      g₀.inner x (riemannOp (LeviCivita (I := I) g₀) x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 2))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 3)))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 1)) := by
  have hsub : unitModel (I := I) (M := M) g₀ 4
      (riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁) x m =
      unitModel (I := I) (M := M) g₀ 4
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁) x m -
        unitModel (I := I) (M := M) g₀ 4
          (riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀) x m := by
    change Tensor0SSpace.toModel
        (((riemannLoweredBackgroundDifference (I := I) (M := M) g₀ g₁).toSection x)
          (unitTensor (I := I) (M := M) x)) m =
      Tensor0SSpace.toModel
          (((riemannLoweredCc (I := I) (M := M) g₀ g₀ g₁).toSection x)
            (unitTensor (I := I) (M := M) x)) m -
        Tensor0SSpace.toModel
          (((riemannLoweredCc (I := I) (M := M) g₀ g₀ g₀).toSection x)
            (unitTensor (I := I) (M := M) x)) m
    rw [riemannLoweredBackgroundDifference, SmoothCcTensor.toSection_sub,
      ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, Tensor0SSpace.toModel_sub,
      sub_apply]
  rw [hsub, riemannLoweredCc_unitModel_apply, riemannLoweredCc_unitModel_apply]

namespace CurvatureCoefficientDifferenceJetTower

instance tensor0SModelNormedSpaceCC {s : ℕ} :
    NormedSpace ℝ (Tensor0SModel s ℝ E) :=
  Tensor0SBundle.tensor0SModelNormedSpace s

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma interiorProduct_toModel_eval_pal (s : ℕ) (x : M) (vv : TangentSpace I x)
    (D : Tensor0SSpace (s + 1) I x) (w : Fin s → E) :
    Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) s x vv D) w =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x vv) w) :=
  Tensor0SBundle.toModel_interiorProduct_apply (I := I) s x vv D w

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_om_single_eq_cotangentToDual (x : M) (om : Tensor0SSpace 1 I x)
    (m : Fin 1 → E) :
    Tensor0SSpace.toModel om m =
      cotangentToDual (I := I) (x := x) om
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)) := by
  rw [show m = (fun _ : Fin 1 => m 0) from by
    funext k; fin_cases k; rfl]
  rw [cotangentToDual_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma cotangentToDual_eq_inner_sharp (g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (ww : TangentSpace I x) :
    cotangentToDual (I := I) (x := x) om ww =
      g₀.inner x ww (inverseMetricSharpFib (I := I) g₀ x om) := by
  rw [g₀.symm x ww (inverseMetricSharpFib (I := I) g₀ x om)]
  rw [inner_sharp_mixed g₀ g₀ x om ww]
  rw [show metricComparisonEndomorphism (I := I) g₀ g₀ x ww = ww from by
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_g0FlatCLM]]

omit [SigmaCompactSpace M] in
theorem sharpFlat_grid_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ S : ℕ → ℝ, (∀ l, 0 ≤ S l) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
          S l * Combinatorics.antidiagonalTupleGrid
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) l := by
  classical
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    invDiff_zero_uniform (I := I) (M := M) hδ₀
  let cid : ℝ := (Module.finrank ℝ E : ℝ) ^ 2
  have hcid_nn : 0 ≤ cid := by
    dsimp [cid]
    positivity
  refine ⟨fun l => 2 * CD l + 2 * cid,
    fun l => by have := hCD_nn l; linarith, ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ0 hbound l x
  set b : ℕ → ℝ := fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
    ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x) with hb_def
  have hb : ∀ j, 0 ≤ b j :=
    fun j => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j) x _
  have hgrid_nn : 0 ≤ Combinatorics.antidiagonalTupleGrid b l :=
    Combinatorics.antidiagonalTupleGrid_nonneg b hb l
  have hsplit : sharpFlatEndoCc (I := I) g₀ g₁ =
      slotInsertEndoCc (I := I) (M := M) g₀ 0 (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁) +
        slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀) := by
    rw [sharpFlatEndoCc_eq_slotInsert g₀ g₁,
      metricComparisonEndomorphismField_eq_diff_add_self g₀ g₁ g₀,
      slotInsertEndoCc_add g₀ 0]
  have hsec : (iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x =
      (iteratedCovGrad (I := I) g₀ 1 1 l
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x +
      (iteratedCovGrad (I := I) g₀ 1 1 l
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x := by
    rw [hsplit, iteratedCovGrad_add, SmoothCcTensor.toSection_add]
    rfl
  rw [hsec]
  refine le_trans (riemannianFiberNormSq_add_le (I := I) (M := M) g₀ 1 (1 + l) x _ _) ?_
  have hA : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((iteratedCovGrad (I := I) g₀ 1 1 l
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) ≤
      CD l * Combinatorics.antidiagonalTupleGrid b l :=
    hCD g₀ g₁ T htie hδ_le hδ0 hbound l x
  have hB : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
      ((iteratedCovGrad (I := I) g₀ 1 1 l
        (slotInsertEndoCc (I := I) (M := M) g₀ 0
          (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x) ≤
      cid * Combinatorics.antidiagonalTupleGrid b l := by
    match l with
    | 0 =>
        rw [iteratedCovGrad_zero]
        rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one]
        rw [← sharpFlatEndoCc_eq_slotInsert g₀ g₀]
        exact riemannianFiberNormSq_idEndo_le (I := I) (M := M) g₀ x
    | (m + 1) =>
        rw [iteratedCovGrad_slotInsert_self_eq_zero g₀ m]
        rw [show ((0 : SmoothCcTensor g₀ 1 (1 + (m + 1))).toSection x) =
            (0 : TensorRSSpace 1 (1 + (m + 1)) I x) from by
          rw [SmoothCcTensor.toSection_zero]; rfl]
        rw [riemannianFiberNormSq_zero (I := I) (M := M) g₀ 1 (1 + (m + 1)) x]
        exact mul_nonneg hcid_nn
          (Combinatorics.antidiagonalTupleGrid_nonneg b hb (m + 1))
  calc 2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x) +
        2 * riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonEndomorphismField (I := I) (M := M) g₀ g₀))).toSection x)
      ≤ 2 * (CD l * Combinatorics.antidiagonalTupleGrid b l) +
          2 * (cid * Combinatorics.antidiagonalTupleGrid b l) := by
        have h1 := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l
            (slotInsertEndoCc (I := I) (M := M) g₀ 0
              (metricComparisonDifferenceEndomorphismField (I := I) g₀ g₁))).toSection x)
        linarith
    _ = (2 * CD l + 2 * cid) * Combinatorics.antidiagonalTupleGrid b l := by ring

omit [SigmaCompactSpace M] in
theorem exists_riemannianFiberNormSq_iteratedCovGrad_sharpFlatEndoCc_tgrid
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ S : ℕ → ℝ, (∀ l, 0 ≤ S l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 1 l
              (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
          S l * Combinatorics.antidiagonalTupleGrid
            (fun j => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j) x
              ((iteratedCovGrad (I := I) g₀ 0 2 j T).toSection x)) l := by
  obtain ⟨S, hS, hbnd⟩ := sharpFlat_grid_uniform (I := I) (M := M) hδ₀
  exact ⟨S, hS, hbnd g₀⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_iteratedCovGrad_order_congr (g : SmoothRiemannianMetric I M)
    (r s : ℕ) {n n' : ℕ} (h : n = n') (S : SmoothCcTensor g r s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g r (s + n) x
        ((iteratedCovGrad (I := I) g r s n S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g r (s + n') x
        ((iteratedCovGrad (I := I) g r s n' S).toSection x) := by
  subst h; rfl

end CurvatureCoefficientDifferenceJetTower

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_topOrderSeparated_le
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ j, 0 ≤ Kc j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
              (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
              (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
          Ktop * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x) ∧
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀) -
              ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
                (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
                (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
          Kc j * ∑ k ∈ Finset.range j,
            riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j - k)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (j - k) T).toSection x) *
              Combinatorics.antidiagonalTupleGrid
                (fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
                  ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x)) (k + 1) := by
  classical
  obtain ⟨S, hS_nn, hS⟩ :=
    exists_riemannianFiberNormSq_iteratedCovGrad_sharpFlatEndoCc_tgrid (I := I) (M := M) g₀ hδ₀
  refine ⟨S 0, hS_nn 0, ?_⟩
  refine ⟨fun j => (j : ℝ) * diagonalGridGrowthFactor (E := E) j * (∑ l ∈ Finset.range (j + 1), S l),
    fun j => mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (diagonalGridGrowthFactor_nonneg (E := E) j))
      (Finset.sum_nonneg (fun l _ => hS_nn l)), ?_⟩
  intro g₁ T htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun l => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + l) x
    ((iteratedCovGrad (I := I) g₀ 0 2 l T).toSection x) with hb_def
  have hb : ∀ l, 0 ≤ b l :=
    fun l => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + l) x _
  constructor
  · rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 1 1 (2 + j)
      (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
      (sharpFlatEndoCc (I := I) g₀ g₁) x]
    refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 1 (2 + j) x
      ((iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁)).toSection x)
      ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x)) ?_
    have hK := riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le (I := I) (M := M) g₀ g₁ T htie j x
    have hF : riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
        ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x) ≤ S 0 := by
      have h0 := hS g₁ T htie hδ_le hδ0 hbound 0 x
      rw [Combinatorics.antidiagonalTupleGrid_zero, mul_one] at h0
      exact h0
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 1 x
            ((sharpFlatEndoCc (I := I) g₀ g₁).toSection x)
        ≤ (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x)) * S 0 :=
          mul_le_mul hK hF
            (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 1 x _)
            (hb (j + 1))
      _ = S 0 * riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j + 1)) x
            ((iteratedCovGrad (I := I) g₀ 0 2 (j + 1) T).toSection x) := by ring
  · have hid : iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀) =
        ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
            (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
            (sharpFlatEndoCc (I := I) g₀ g₁) +
          ∑ k ∈ Finset.range j,
            ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (2 + j)
              (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j (k + 1))
              (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) (sharpFlatEndoCc (I := I) g₀ g₁)) := by
      rw [connectionDifferenceSection_eq_operatorFieldComposition_raisedKoszul_sharpFlatEndoCc (I := I) (M := M) g₀ g₁]
      rw [iteratedCovGrad_operatorFieldComposition_eq (I := I) (M := M) g₀ 1 1 2
        (raisedKoszul (I := I) g₀ g₁) (sharpFlatEndoCc (I := I) g₀ g₁) j]
      rw [Finset.sum_range_succ' (fun k =>
        ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + k) (2 + j)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j k)
          (iteratedCovGrad (I := I) g₀ 1 1 k (sharpFlatEndoCc (I := I) g₀ g₁))) j]
      have hf0 : ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + 0) (2 + j)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j 0)
          (iteratedCovGrad (I := I) g₀ 1 1 0 (sharpFlatEndoCc (I := I) g₀ g₁)) =
          ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
            (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
            (sharpFlatEndoCc (I := I) g₀ g₁) :=
        congrArg (fun Z : SmoothCcTensor g₀ 1 (2 + j) =>
          ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j) Z (sharpFlatEndoCc (I := I) g₀ g₁))
          (operatorFieldApplicationLeibnizPsi_zero_right (I := I) (M := M) g₀ 1 2
            (raisedKoszul (I := I) g₀ g₁) j)
      rw [hf0]
      exact add_comm _ _
    have hsub : iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀) -
        ccOperatorFieldComp (I := I) (M := M) g₀ 1 1 (2 + j)
          (iteratedCovGrad (I := I) g₀ 1 2 j (raisedKoszul (I := I) g₀ g₁))
          (sharpFlatEndoCc (I := I) g₀ g₁) =
        ∑ k ∈ Finset.range j,
          ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (2 + j)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j (k + 1))
            (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) (sharpFlatEndoCc (I := I) g₀ g₁)) := by
      rw [hid]
      exact add_sub_cancel_left _ _
    rw [hsub]
    rw [SmoothCcTensor.toSection_sum_apply]
    refine le_trans (riemannianFiberNormSq_sum_le_card_mul (I := I) (M := M) g₀ 1 (2 + j) x
      (Finset.range j) (fun k =>
        (ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (2 + j)
          (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j (k + 1))
          (iteratedCovGrad (I := I) g₀ 1 1 (k + 1)
            (sharpFlatEndoCc (I := I) g₀ g₁))).toSection x)) ?_
    rw [Finset.card_range]
    have hstep : (∑ k ∈ Finset.range j,
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((ccOperatorFieldComp (I := I) (M := M) g₀ 1 (1 + (k + 1)) (2 + j)
            (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j (k + 1))
            (iteratedCovGrad (I := I) g₀ 1 1 (k + 1)
              (sharpFlatEndoCc (I := I) g₀ g₁))).toSection x)) ≤
        ∑ k ∈ Finset.range j,
          diagonalGridGrowthFactor (E := E) j * (∑ l ∈ Finset.range (j + 1), S l) *
            (riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + (j - k)) x
                ((iteratedCovGrad (I := I) g₀ 0 2 (j - k) T).toSection x) *
              Combinatorics.antidiagonalTupleGrid b (k + 1)) := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      have hk_lt : k < j := Finset.mem_range.mp hk
      rw [operatorFieldComposition_toSection (I := I) (M := M) g₀ 1 (1 + (k + 1)) (2 + j)
        (operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j (k + 1))
        (iteratedCovGrad (I := I) g₀ 1 1 (k + 1) (sharpFlatEndoCc (I := I) g₀ g₁)) x]
      refine le_trans (riemannianFiberNormSq_compRS_le_mul (I := I) (M := M) g₀ 1 (1 + (k + 1))
        (2 + j) x
        ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j
          (k + 1)).toSection x)
        ((iteratedCovGrad (I := I) g₀ 1 1 (k + 1)
          (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)) ?_
      have hPsi : riemannianFiberNormSq (I := I) (M := M) g₀ (1 + (k + 1)) (2 + j) x
          ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j
            (k + 1)).toSection x) ≤
          diagonalGridGrowthFactor (E := E) j * b (j - k) := by
        have hE3 := riemannianFiberNormSq_iteratedCovGrad_operatorFieldApplicationLeibnizPsi_window_le (I := I) (M := M) g₀ 1 2
          (raisedKoszul (I := I) g₀ g₁) j (k + 1) 0 (by omega : k + 1 ≤ j) x
        rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g₀ 1 2
          (show (j - (k + 1)) + 0 = j - (k + 1) from by omega)
          (raisedKoszul (I := I) g₀ g₁) x] at hE3
        refine le_trans hE3 (mul_le_mul_of_nonneg_left ?_ (diagonalGridGrowthFactor_nonneg (E := E) j))
        have hK := riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le (I := I) (M := M) g₀ g₁ T htie
          (j - (k + 1)) x
        rw [riemannianFiberNormSq_iteratedCovGrad_order_congr (I := I) (M := M) g₀ 0 2
          (show (j - (k + 1)) + 1 = j - k from by omega) T x] at hK
        exact hK
      have hF : riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (k + 1)) x
          ((iteratedCovGrad (I := I) g₀ 1 1 (k + 1)
            (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
          S (k + 1) * Combinatorics.antidiagonalTupleGrid b (k + 1) :=
        hS g₁ T htie hδ_le hδ0 hbound (k + 1) x
      have hgrid_nn : 0 ≤ Combinatorics.antidiagonalTupleGrid b (k + 1) :=
        Combinatorics.antidiagonalTupleGrid_nonneg b hb (k + 1)
      have hSk_le : S (k + 1) ≤ ∑ l ∈ Finset.range (j + 1), S l :=
        Finset.single_le_sum (f := S) (fun l _ => hS_nn l)
          (Finset.mem_range.mpr (by omega : k + 1 < j + 1))
      calc riemannianFiberNormSq (I := I) (M := M) g₀ (1 + (k + 1)) (2 + j) x
              ((operatorFieldApplicationLeibnizPsi (I := I) (M := M) g₀ 1 2 (raisedKoszul (I := I) g₀ g₁) j
                (k + 1)).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + (k + 1)) x
              ((iteratedCovGrad (I := I) g₀ 1 1 (k + 1)
                (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)
          ≤ (diagonalGridGrowthFactor (E := E) j * b (j - k)) *
              (S (k + 1) * Combinatorics.antidiagonalTupleGrid b (k + 1)) := by
            refine mul_le_mul hPsi hF
              (riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + (k + 1)) x _) ?_
            exact mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) j) (hb (j - k))
        _ ≤ (diagonalGridGrowthFactor (E := E) j * b (j - k)) *
              ((∑ l ∈ Finset.range (j + 1), S l) *
                Combinatorics.antidiagonalTupleGrid b (k + 1)) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hSk_le hgrid_nn) ?_
            exact mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) j) (hb (j - k))
        _ = diagonalGridGrowthFactor (E := E) j * (∑ l ∈ Finset.range (j + 1), S l) *
              (b (j - k) * Combinatorics.antidiagonalTupleGrid b (k + 1)) := by ring
    refine le_trans (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg j)) (le_of_eq ?_)
    rw [← Finset.mul_sum]
    ring

namespace CurvatureCoefficientDifferenceJetTower

def connectionDifferenceTermFieldPt (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x)) :=
  ⟨fun x : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x,
    bilinEndoField_contMDiff (I := I) (M := M)
      (fun x : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x)
      (fun V0 W => PDE.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ V0.contMDiff W.contMDiff)⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
lemma connectionDifferenceTermFieldPt_apply (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁ x = PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma connectionDifferenceSection_eq_termSlotEndoCc_zero (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceSection (I := I) g₁ g₀ =
      bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro om
  apply tensor0SSpace_ext (I := I) 2 x
  intro v
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x) om) v =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0
          (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁)).toSection x) om) v
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0
          (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁)).toSection x) om) =
      termSlotFib (I := I) (M := M) 0 x (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁ x) om
      from rfl]
  rw [termSlotFib_apply_eval (I := I) (M := M) 0 x
    (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁ x) om v]
  rw [slotInsertEndomorphism_apply_natural]
  rw [show (Function.update (Matrix.vecTail v) 0
        (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁ x (v 0)
          (Matrix.vecTail v 0))) =
      (fun _ : Fin 1 =>
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (v 0) (v 1)) from by
    funext k
    rw [show k = (0 : Fin 1) from Subsingleton.elim k 0]
    rw [Function.update_self]
    rfl]
  rw [show ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x) om) =
      connectionDifferencePairing (I := I) g₁ g₀ x om from rfl]
  rw [Tensor0SSpace.eval_eq]
  rw [connectionDifferencePairing_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
lemma termSlotEndoCc_one_eq_reindex_slotExtend (g₀ : SmoothRiemannianMetric I M)
    (Term : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
        (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
          (slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
        (Equiv.swap (0 : Fin 2) 1) := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  apply ContinuousLinearMap.ext
  intro D
  apply tensor0SSpace_ext (I := I) 3 x
  intro w
  have hτ0 : (finRotate 3).symm (0 : Fin 3) = (2 : Fin 3) := by decide
  have hτ1 : (finRotate 3).symm (1 : Fin 3) = (0 : Fin 3) := by decide
  have hτ2 : (finRotate 3).symm (2 : Fin 3) = (1 : Fin 3) := by decide
  set D' : Tensor0SSpace 2 I x := Tensor0SSpace.ofModel
    (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
      (Tensor0SSpace.toModel D)) with hD'_def
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x) D) w =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 1 Term).toSection x) D) =
        termSlotFib (I := I) (M := M) 1 x (Term x) D from rfl]
    rw [termSlotFib_apply_eval (I := I) (M := M) 1 x (Term x) D w]
    rw [slotInsertEndomorphism_apply_natural]
  have e1 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          tensorRSDomDomCongr (finRotate 3).symm
            ((slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') w := by
    have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (slotExtend (I := I) (M := M) g₀ 1 2 (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)))
          (Equiv.swap (0 : Fin 2) 1)).toSection x) D) =
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          tensorRSDomDomCongr (finRotate 3).symm
            ((slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') := by
      rw [reindexCoefficientInputSlots_toSection]
      rw [reindexCoefficientInputSlotsFiber_apply (I := I) 2 3 (Equiv.swap (0 : Fin 2) 1) x
        (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (rsDomDomCongrSection (I := I) (M := M) g₀ 2 3 (finRotate 3).symm
            (slotExtend (I := I) (M := M) g₀ 1 2
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term))).toSection x) D]
      rw [← hD'_def]
      rw [rsDomDomCongrSection_toSection]
    exact congrArg (fun t : Tensor0SSpace 3 I x => Tensor0SSpace.eval t w) h1
  have e2 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        tensorRSDomDomCongr (finRotate 3).symm
          ((slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x)) D') w =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D')
        (fun i => w ((finRotate 3).symm i)) := by
    rw [rsDomDomCongr_apply_eval (I := I) (M := M) (finRotate 3).symm
      ((slotExtend (I := I) (M := M) g₀ 1 2
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D']
  have e3 : Tensor0SSpace.eval
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (slotExtend (I := I) (M := M) g₀ 1 2
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D')
      (fun i => w ((finRotate 3).symm i)) =
      Tensor0SSpace.eval
        (termSlotFib (I := I) (M := M) 0 x (Term x)
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0))))
        (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
          (slotExtend (I := I) (M := M) g₀ 1 2
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term)).toSection x) D') =
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x).symm
          ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
              (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term).toSection x).comp
            (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D')) from rfl]
    rw [show (fun i => w ((finRotate 3).symm i)) =
        Fin.cons (w ((finRotate 3).symm 0))
          (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) from by
      funext k
      refine Fin.cases rfl (fun j => rfl) k]
    have hkey := TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 2)
      (T := (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x).symm
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 Term).toSection x).comp
          (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D')))
      (v0 := w ((finRotate 3).symm 0))
      (vs := Matrix.vecTail (fun i => w ((finRotate 3).symm i)))
    rw [ContinuousLinearEquiv.apply_symm_apply] at hkey
    rw [← hkey]
    rfl
  have e4 : Tensor0SSpace.eval
      (termSlotFib (I := I) (M := M) 0 x (Term x)
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0))))
      (Matrix.vecTail (fun i => w ((finRotate 3).symm i))) =
      Tensor0SSpace.eval
        (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
        (fun _ : Fin 1 =>
          Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2))) := by
    rw [termSlotFib_apply_eval (I := I) (M := M) 0 x (Term x)
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
      (Matrix.vecTail (fun i => w ((finRotate 3).symm i)))]
    rw [slotInsertEndomorphism_apply_natural]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [Function.update_self]
    rfl
  have e5 : Tensor0SSpace.eval
      (tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x D' (w ((finRotate 3).symm 0)))
      (fun _ : Fin 1 =>
        Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2))) =
      Tensor0SSpace.eval D'
        (Fin.cons (w ((finRotate 3).symm 0))
          (fun _ : Fin 1 =>
            Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))) :=
    TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M) (n := 1)
      (T := D') (v0 := w ((finRotate 3).symm 0))
      (vs := fun _ : Fin 1 =>
        Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))
  have e6 : Tensor0SSpace.eval D'
      (Fin.cons (w ((finRotate 3).symm 0))
        (fun _ : Fin 1 =>
          Term x (w ((finRotate 3).symm 1)) (w ((finRotate 3).symm 2)))) =
      Tensor0SSpace.eval D
        (Function.update (Matrix.vecTail w) 0 (Term x (w 0) (Matrix.vecTail w 0))) := by
    rw [hD'_def, Tensor0SSpace.eval_ofModel, ContinuousMultilinearMap.domDomCongr_apply,
      ← Tensor0SSpace.toModel_apply_tangent]
    rw [hτ0, hτ1, hτ2]
    congr 1
    funext k
    refine Fin.cases ?_ ?_ k
    · rw [show (Function.update (Matrix.vecTail w) 0
            (Term x (w 0) (Matrix.vecTail w 0)) (0 : Fin 2)) =
          Term x (w 0) (Matrix.vecTail w 0) from Function.update_self _ _ _]
      rfl
    · intro j
      refine Fin.cases ?_ (fun j2 => j2.elim0) j
      rw [show (Fin.succ (0 : Fin 1)) = (1 : Fin 2) from rfl]
      rw [Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
      rfl
  rw [← Tensor0SSpace.eval_eq, ← Tensor0SSpace.eval_eq]
  rw [hLHS, e1, e2, e3, e4, e5, e6]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_iteratedCovGrad_termSlotPass_connectionDifferenceTerm_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 2 (3 + j) x
        ((iteratedCovGrad (I := I) g₀ 2 3 j
          (termSlotEndoPassZeroCc (I := I) (M := M) g₀
            (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))).toSection x) ≤
      (Module.finrank ℝ E : ℝ) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
          ((iteratedCovGrad (I := I) g₀ 1 2 j (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) := by
  rw [riemannianFiberNormSq_iteratedCovGrad_termSlotEndoPassZeroCc_eq (I := I) (M := M) g₀
    (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁) j x]
  rw [termSlotEndoCc_one_eq_reindex_slotExtend (I := I) (M := M) g₀
    (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁)]
  rw [riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq (I := I) (M := M) g₀ 2 3
    (Equiv.swap (0 : Fin 2) 1) (finRotate 3).symm
    (slotExtend (I := I) (M := M) g₀ 1 2
      (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁))) j x]
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le (I := I) (M := M) g₀ 1 2
    (bilinearSlotInsertionCoefficient (I := I) (M := M) g₀ 0 (connectionDifferenceTermFieldPt (I := I) (M := M) g₀ g₁)) j x) ?_
  rw [← connectionDifferenceSection_eq_termSlotEndoCc_zero (I := I) (M := M) g₀ g₁]

end CurvatureCoefficientDifferenceJetTower

omit [SigmaCompactSpace M] in
theorem connectionDifference_grid_uniform
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ CA : ℕ → ℝ, (∀ j, 0 ≤ CA j) ∧
      ∀ (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 1 2 j
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
          CA j * ∑ k ∈ Finset.range (j + 2),
            Combinatorics.antidiagonalTupleGrid
              (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
                ((iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x)) k := by
  classical
  obtain ⟨S, hS_nn, hS⟩ := sharpFlat_grid_uniform (I := I) (M := M) hδ₀
  refine ⟨fun j => diagonalGridGrowthFactor (E := E) j *
      ∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1 - i), S l,
    fun j => mul_nonneg (diagonalGridGrowthFactor_nonneg (E := E) j)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun l _ => hS_nn l), ?_⟩
  intro g₀ g₁ T htie δ hδ_le hδ0 hbound j x
  set b : ℕ → ℝ := fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
    ((iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x) with hb_def
  have hb : ∀ j', 0 ≤ b j' :=
    fun j' => riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 0 (2 + j') x _
  set G : ℝ := ∑ k ∈ Finset.range (j + 2), Combinatorics.antidiagonalTupleGrid b k with hG_def
  clear_value G
  have hG_nn : 0 ≤ G := by
    rw [hG_def]
    exact Finset.sum_nonneg fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k
  have hcell : ∀ i ∈ Finset.range (j + 1), ∀ l ∈ Finset.range (j + 1 - i),
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
          ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
          ((iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x) ≤
      S l * G := by
    intro i hi l hl
    have h1 := riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le (I := I) (M := M) g₀ g₁ T htie i x
    have h2 := hS g₀ g₁ T htie hδ_le hδ0 hbound l x
    have h1_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (2 + i) x
      ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
    have h2_nn := riemannianFiberNormSq_nonneg (I := I) (M := M) g₀ 1 (1 + l) x
      ((iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)
    have hb_le_grid : b (i + 1) * Combinatorics.antidiagonalTupleGrid b l ≤
        Combinatorics.antidiagonalTupleGrid b (l + (i + 1)) :=
      Combinatorics.single_factor_mul_antidiagonalTupleGrid_le b hb l (i + 1) (by omega)
    have hgrid_le_G : Combinatorics.antidiagonalTupleGrid b (l + (i + 1)) ≤ G := by
      rw [hG_def]
      refine Finset.single_le_sum
        (f := fun k => Combinatorics.antidiagonalTupleGrid b k)
        (fun k _ => Combinatorics.antidiagonalTupleGrid_nonneg b hb k) ?_
      rw [Finset.mem_range] at hi hl ⊢
      omega
    calc riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
            ((iteratedCovGrad (I := I) g₀ 1 1 l (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)
        ≤ b (i + 1) * (S l * Combinatorics.antidiagonalTupleGrid b l) := by
          exact mul_le_mul h1 h2 h2_nn (hb (i + 1))
      _ = S l * (b (i + 1) * Combinatorics.antidiagonalTupleGrid b l) := by ring
      _ ≤ S l * Combinatorics.antidiagonalTupleGrid b (l + (i + 1)) := by
          exact mul_le_mul_of_nonneg_left hb_le_grid (hS_nn l)
      _ ≤ S l * G := by
          exact mul_le_mul_of_nonneg_left hgrid_le_G (hS_nn l)
  refine le_trans (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_diagonalProductGrid_le
    (I := I) (M := M) g₀ g₁ j x) ?_
  have hsum : (∑ i ∈ Finset.range (j + 1),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
            ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
          ∑ l ∈ Finset.range (j + 1 - i),
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 1 l
                (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)) ≤
      (∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1 - i), S l) * G := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    calc (∑ l ∈ Finset.range (j + 1 - i),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
              ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
            riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
              ((iteratedCovGrad (I := I) g₀ 1 1 l
                (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x))
        ≤ ∑ l ∈ Finset.range (j + 1 - i), S l * G :=
          Finset.sum_le_sum fun l hl => hcell i hi l hl
      _ = (∑ l ∈ Finset.range (j + 1 - i), S l) * G := by
          rw [Finset.sum_mul]
  calc diagonalGridGrowthFactor (E := E) j *
        ∑ i ∈ Finset.range (j + 1),
          riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + i) x
              ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x) *
            ∑ l ∈ Finset.range (j + 1 - i),
              riemannianFiberNormSq (I := I) (M := M) g₀ 1 (1 + l) x
                ((iteratedCovGrad (I := I) g₀ 1 1 l
                  (sharpFlatEndoCc (I := I) g₀ g₁)).toSection x)
      ≤ diagonalGridGrowthFactor (E := E) j *
          ((∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1 - i), S l) * G) :=
        mul_le_mul_of_nonneg_left hsum (diagonalGridGrowthFactor_nonneg (E := E) j)
    _ = (diagonalGridGrowthFactor (E := E) j *
          ∑ i ∈ Finset.range (j + 1), ∑ l ∈ Finset.range (j + 1 - i), S l) * G := by
        ring

omit [SigmaCompactSpace M] in
theorem exists_riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_tgrid
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ CA : ℕ → ℝ, (∀ j, 0 ≤ CA j) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hbound : gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
        (j : ℕ) (x : M),
        riemannianFiberNormSq (I := I) (M := M) g₀ 1 (2 + j) x
            ((iteratedCovGrad (I := I) g₀ 1 2 j
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ≤
          CA j * ∑ k ∈ Finset.range (j + 2),
            Combinatorics.antidiagonalTupleGrid
              (fun j' => riemannianFiberNormSq (I := I) (M := M) g₀ 0 (2 + j') x
                ((iteratedCovGrad (I := I) g₀ 0 2 j' T).toSection x)) k := by
  obtain ⟨CA, hCA, hbnd⟩ := connectionDifference_grid_uniform (I := I) (M := M) hδ₀
  exact ⟨CA, hCA, hbnd g₀⟩

end RiemannLoweredDifference

end Spectral
end Analysis
end DifferentialGeometry

end
