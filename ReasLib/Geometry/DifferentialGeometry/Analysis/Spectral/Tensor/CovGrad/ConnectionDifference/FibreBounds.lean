/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.TensorSymmetrizationNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ConnectionBicontraction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricFibreBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq_eq_sum_component_sq_of_basis)

open DifferentialGeometry.SmoothRiemannianMetric (metric_inner_cauchy_schwarz_sq)
open DifferentialGeometry.TensorMetric
  (exists_tangent_orthonormalBasisRS_with_norm_sum fiberNormSqComponent riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

private lemma le_of_two_sq_le_two_mul {p K : ℝ} (hK : 0 ≤ K)
    (h : 2 * p ^ 2 ≤ 2 * K * p) : p ≤ K := by
  nlinarith only [hK, h]

private def covGrad3Eval
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  Tensor0SSpace.eval
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (covGrad (I := I) (M := M) g₀ 0 2 (ccTensor02Symm (I := I) g₀ T)).toSection x)
      (unitZeroSec (I := I) (M := M) x))
    (Fin.cons (P x) (Fin.cons (Q x) ![R x]))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covGrad3Eval_eq_metricDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covGrad3Eval (I := I) (M := M) g₀ T P Q R x =
      metricDiffCovDeriv (I := I) g₁ g₀
        (fun b => P b) (fun b => Q b) (fun b => R b) x := by
  have hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) g₀ T) b u w =
        g₁.inner b u w - g₀.inner b u w :=
    smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (I := I) (M := M) g₀ g₁ T hg₁
  rw [covGrad3Eval,
    covGrad02_unitModel_eval_eq_metricDiffCovDeriv_sub (I := I) (M := M) g₀ g₁ g₀
      (ccTensor02Symm (I := I) g₀ T) hbil P Q R x]
  have hzero : metricDiffCovDeriv (I := I) g₀ g₀
      (fun b => P b) (fun b => Q b) (fun b => R b) x = 0 := by
    unfold metricDiffCovDeriv; rw [sub_self]
  rw [hzero, sub_zero]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma connectionDifference_inner_eq_half_covGrad3Eval
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    2 * g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x) (X x)) (Z x) =
      covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
        + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x
        - covGrad3Eval (I := I) (M := M) g₀ T Z X Y x := by
  rw [covGrad3Eval_eq_metricDiff (I := I) (M := M) g₀ g₁ T hg₁ X Y Z x,
    covGrad3Eval_eq_metricDiff (I := I) (M := M) g₀ g₁ T hg₁ Y X Z x,
    covGrad3Eval_eq_metricDiff (I := I) (M := M) g₀ g₁ T hg₁ Z X Y x]
  exact connectionDifference_koszul_metricDiff (I := I) g₁ g₀
    X.mdifferentiableAt Y.mdifferentiableAt Z.mdifferentiableAt

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma abs_covGrad3Eval_le
    (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    letI : Bundle.RiemannianBundle
        (fun y : M => Tensor0SBundle.TensorRSSpace 0 3 I y) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
    |covGrad3Eval (I := I) (M := M) g₀ T P Q R x| ≤
      ‖((covGrad (I := I) (M := M) g₀ 0 2 (ccTensor02Symm (I := I) g₀ T)).toSection x :
          Tensor0SBundle.TensorRSSpace 0 3 I x)‖ *
        Real.sqrt (g₀.inner x (P x) (P x)) *
          Real.sqrt (g₀.inner x (Q x) (Q x)) *
            Real.sqrt (g₀.inner x (R x) (R x)) := by
  let instTens : Bundle.RiemannianBundle
      (fun y : M => Tensor0SBundle.TensorRSSpace 0 3 I y) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  let W := (covGrad (I := I) (M := M) g₀ 0 2 (ccTensor02Symm (I := I) g₀ T)).toSection x
  have h := TensorMetric.abs_unit_eval_le_sqrt_riemannianFiberNormSq g₀ x W ![P x, Q x, R x]
  rw [riemannianFiberNormSq_eq_bundle_norm_sq, Real.sqrt_sq (norm_nonneg W),
    Fin.prod_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_assoc] at h ⊢
  exact h

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M) (v w : TangentSpace I x),
      letI : Bundle.RiemannianBundle
          (fun y : M => Tensor0SBundle.TensorRSSpace 0 3 I y) :=
        Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      Real.sqrt (g₀.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w)
          (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w)) ≤
        C * ‖((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            Tensor0SBundle.TensorRSSpace 0 3 I x)‖ *
          Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w) := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => Tensor0SBundle.TensorRSSpace 0 3 I y) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  have hceil0 : 0 < 1 - δ₀ := by linarith
  refine ⟨(1 / (1 - δ₀)) * (3 / 2), by positivity, ?_⟩
  intro g₁ T h δ hδ hδ0 hbound x v w
  have hcoeff : 0 < 1 - δ := by linarith
  have hg₁ : ∀ (b : M) (u₁ u₂ : TangentSpace I b),
      g₁.inner b u₁ u₂ = g₀.inner b u₁ u₂ + ccTensorBilinSymm (I := I) g₀ T b u₁ u₂ :=
    fun b u₁ u₂ => h b u₁ u₂
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x w).choose with hX_def
  set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x v).choose with hY_def
  have hXx : X x = w := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x w).choose_spec
  have hYx : Y x = v := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x v).choose_spec
  set u : TangentSpace I x := PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x v w with hu_def
  have hu_eq : PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x) (X x) = u := by
    rw [hXx, hYx]
  set θ : Tensor0SSpace 1 I x := koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x
    with hθ_def
  have hu_sharp : u = inverseMetricSharpFib (I := I) g₁ x θ := by
    rw [← hu_eq, hθ_def]
    exact connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ X Y x
  set p : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x θ with hp_def
  have hθ_flat : θ = g0FlatCLM (I := I) g₀ x p := by
    rw [hp_def, g0FlatCLM_inverseMetricSharpFib (I := I) g₀ x θ]
  set Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x p).choose with hZ_def
  have hZx : Z x = p := (ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x p).choose_spec
  set Nv : ℝ := Real.sqrt (g₀.inner x v v) with hNv_def
  set Nw : ℝ := Real.sqrt (g₀.inner x w w) with hNw_def
  set Np : ℝ := Real.sqrt (g₀.inner x p p) with hNp_def
  set Gnorm : ℝ := ‖((covGrad (I := I) (M := M) g₀ 0 2 (ccTensor02Symm (I := I) g₀ T)).toSection x :
      Tensor0SBundle.TensorRSSpace 0 3 I x)‖ with hGnorm_def
  have hNv_nn : 0 ≤ Nv := Real.sqrt_nonneg _
  have hNw_nn : 0 ≤ Nw := Real.sqrt_nonneg _
  have hNp_nn : 0 ≤ Np := Real.sqrt_nonneg _
  have hGnorm_nn : 0 ≤ Gnorm := norm_nonneg _
  have hpp_eq : g₀.inner x p p = g₁.inner x u (Z x) := by
    have h1 : g₀.inner x p p =
        cotangentToDualLinear (I := I) θ p := by
      rw [hp_def, inverseMetricSharpFib_inner (I := I) g₀ x θ p]
    rw [h1, cotangentToDualLinear_apply]
    rw [show cotangentToDual (I := I) θ p = cotangentToDual (I := I) θ (Z x) from by
      rw [hZx]]
    rw [hθ_def]
    rw [koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ X Y x (Z x)]
    rw [hu_eq]
  have hkoszul : 2 * g₁.inner x u (Z x) =
      covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
        + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x
        - covGrad3Eval (I := I) (M := M) g₀ T Z X Y x := by
    have h := connectionDifference_inner_eq_half_covGrad3Eval (I := I) (M := M) g₀ g₁ T hg₁ X Y Z x
    rw [hu_eq] at h
    exact h
  have hbd1 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T X Y Z x
  have hbd2 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T Y X Z x
  have hbd3 := abs_covGrad3Eval_le (I := I) (M := M) g₀ T Z X Y x
  rw [hXx, hYx, hZx, ← hGnorm_def, ← hNv_def, ← hNw_def, ← hNp_def] at hbd1 hbd2 hbd3
  have htriple : |2 * g₀.inner x p p| ≤ 3 * Gnorm * Nv * Nw * Np := by
    rw [hpp_eq, hkoszul]
    have hsum : |covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
          + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x
          - covGrad3Eval (I := I) (M := M) g₀ T Z X Y x| ≤
        |covGrad3Eval (I := I) (M := M) g₀ T X Y Z x|
          + |covGrad3Eval (I := I) (M := M) g₀ T Y X Z x|
          + |covGrad3Eval (I := I) (M := M) g₀ T Z X Y x| := by
      have ht1 := abs_sub (covGrad3Eval (I := I) (M := M) g₀ T X Y Z x
          + covGrad3Eval (I := I) (M := M) g₀ T Y X Z x)
        (covGrad3Eval (I := I) (M := M) g₀ T Z X Y x)
      have ht2 := abs_add_le (covGrad3Eval (I := I) (M := M) g₀ T X Y Z x)
        (covGrad3Eval (I := I) (M := M) g₀ T Y X Z x)
      linarith [ht1, ht2]
    refine hsum.trans ?_
    nlinarith only [hbd1, hbd2, hbd3, hGnorm_nn, hNv_nn, hNw_nn, hNp_nn]
  have hNp_le : Np ≤ (3 / 2) * Gnorm * Nv * Nw := by
    have hpp_nn : 0 ≤ g₀.inner x p p := metric_inner_self_nonneg (I := I) (M := M) g₀ x p
    have hNp_sq : Np ^ 2 = g₀.inner x p p := by
      rw [hNp_def, Real.sq_sqrt hpp_nn]
    have htriple' : 2 * g₀.inner x p p ≤ 3 * Gnorm * Nv * Nw * Np := by
      have := (abs_le.mp htriple).2
      linarith [this]
    have hK_nn : 0 ≤ (3 / 2) * Gnorm * Nv * Nw :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hGnorm_nn) hNv_nn) hNw_nn
    apply le_of_two_sq_le_two_mul hK_nn
    calc
      2 * Np ^ 2 = 2 * g₀.inner x p p := by rw [hNp_sq]
      _ ≤ 3 * Gnorm * Nv * Nw * Np := htriple'
      _ = 2 * ((3 / 2) * Gnorm * Nv * Nw) * Np := by ring
  have hneumann : Real.sqrt (g₀.inner x u u) ≤ (1 / (1 - δ)) * Np := by
    have hsfib := norm_inverseMetricSharpFib_g0Flat_le
      (I := I) (M := M) g₀ g₁ (ccTensorBilinSymm (I := I) g₀ T) hg₁
      (by linarith : δ < 1) hδ0 hbound x p
    rw [← hNp_def] at hsfib
    have huu : g₀.inner x u u =
        g₀.inner x (inverseMetricSharpFib (I := I) g₁ x
            (g0FlatCLM (I := I) g₀ x p))
          (inverseMetricSharpFib (I := I) g₁ x (g0FlatCLM (I := I) g₀ x p)) := by
      rw [hu_sharp, ← hθ_flat]
    rw [huu]
    exact hsfib
  set Gt := ‖((iteratedCovGrad g₀ 0 2 1 T).toSection x : TensorRSSpace 0 3 I x)‖ with hGt_def
  have hGt_nn : 0 ≤ Gt := norm_nonneg _
  have hGle : Gnorm ≤ Gt := norm_iteratedCovGrad_tensorSymmetrization_pointwise_le g₀ T 1 x
  have hinv_le : 1 / (1 - δ) ≤ 1 / (1 - δ₀) := by
    rw [div_le_div_iff₀ hcoeff hceil0]; linarith
  have hstep : Real.sqrt (g₀.inner x u u) ≤ (1 / (1 - δ)) * ((3 / 2) * Gnorm * Nv * Nw) := by
    refine hneumann.trans ?_
    have hinv_nn : 0 ≤ 1 / (1 - δ) := by positivity
    exact mul_le_mul_of_nonneg_left hNp_le hinv_nn
  refine hstep.trans ?_
  have hbase_nn : 0 ≤ (3 / 2) * Gnorm * Nv * Nw :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hGnorm_nn) hNv_nn) hNw_nn
  have h1 : (1 / (1 - δ)) * ((3 / 2) * Gnorm * Nv * Nw) ≤
      (1 / (1 - δ₀)) * ((3 / 2) * Gnorm * Nv * Nw) :=
    mul_le_mul_of_nonneg_right hinv_le hbase_nn
  refine h1.trans ?_
  have hinv₀_nn : 0 ≤ 1 / (1 - δ₀) := by positivity
  have hGmul : (3 / 2) * Gnorm * Nv * Nw ≤ (3 / 2) * Gt * Nv * Nw := by
    have hf : (3 / 2 : ℝ) * Gnorm ≤ (3 / 2) * Gt := by linarith
    have hf2 : (3 / 2) * Gnorm * Nv ≤ (3 / 2) * Gt * Nv :=
      mul_le_mul_of_nonneg_right hf hNv_nn
    exact mul_le_mul_of_nonneg_right hf2 hNw_nn
  have hcombine : (1 / (1 - δ₀)) * ((3 / 2) * Gnorm * Nv * Nw) ≤
      (1 / (1 - δ₀)) * ((3 / 2) * Gt * Nv * Nw) :=
    mul_le_mul_of_nonneg_left hGmul hinv₀_nn
  refine hcombine.trans ?_
  have hfinal : (1 / (1 - δ₀)) * ((3 / 2) * Gt * Nv * Nw) =
      (1 / (1 - δ₀)) * (3 / 2) * Gt * Nv * Nw := by ring
  rw [hfinal]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_connectionDifferenceFib
    (g₁ g₀ : SmoothRiemannianMetric I M) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin 2 → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        (connectionDifferenceFib (I := I) g₁ g₀ x) n e K J =
      g₀.inner x (e (K 0))
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1))) := by
  unfold fiberNormSqComponent
  have happly : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          connectionDifferenceFib (I := I) g₁ g₀ x)
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compContinuousLinearMap
            (fun k => g₀.inner x (e (K k))))))
      (fun k => e (J k)) =
      Tensor0SSpace.eval
        ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
          ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 1) ℝ).compContinuousLinearMap
            (fun k => g₀.inner x (e (K k)))))
        (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          (e (J 0)) (e (J 1))) := by
    rw [Tensor0SSpace.eval_eq, connectionDifferenceFib_apply_eval, Tensor0SSpace.eval_eq]
  rw [happly, Tensor0SSpace.eval_fiber_equiv_symm,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_one]

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connectionDifferenceSection_riemannianFiberNormSq_le_iteratedCovGrad_of_lt_one
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g₁ : SmoothRiemannianMetric I M)
      (T : SmoothCcTensor g₀ 0 2)
      {δ : ℝ} (_hδ : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
      (_h : ∀ y v w, g₁.inner y v w =
        g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
      (_hbound : metricCauchySchwarzBound (I := I) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
      (x : M),
      letI : Bundle.RiemannianBundle
          (fun y : M => Tensor0SBundle.TensorRSSpace 0 3 I y) :=
        Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
      riemannianFiberNormSq (I := I) (M := M) g₀ 1 2 x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) ≤
        C ^ 2 * ‖((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
            Tensor0SBundle.TensorRSSpace 0 3 I x)‖ ^ 2 := by
  classical
  let instTens : Bundle.RiemannianBundle
      (fun y : M => Tensor0SBundle.TensorRSSpace 0 3 I y) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g₀ 0 3
  obtain ⟨C₀, hC₀0, hpw⟩ :=
    connectionDifference_gFibreNorm_le_iteratedCovGrad_of_lt_one (I := I) (M := M) g₀ hδ₀
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * C₀, by positivity, ?_⟩
  intro g₁ T δ hδ hδ0 h hbound x
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, hrepr_v, hsum⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g₀ 0 2 x
  have hnE : n = Module.finrank ℝ E := hn
  set G : ℝ := ‖((iteratedCovGrad (I := I) g₀ 0 2 1 T).toSection x :
      Tensor0SBundle.TensorRSSpace 0 3 I x)‖ with hG_def
  have hG_nn : 0 ≤ G := norm_nonneg _
  have hconnectionDifferenceSec : (connectionDifferenceSection (I := I) g₁ g₀).toSection x =
      connectionDifferenceFib (I := I) g₁ g₀ x :=
    connectionDifferenceSection_toSection (I := I) g₁ g₀ x
  rw [hconnectionDifferenceSec]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 1 2 x
    (connectionDifferenceFib (I := I) g₁ g₀ x) e bse hnE hbse horth]
  have heach : ∀ (K : Fin 1 → Fin n) (J : Fin 2 → Fin n),
      (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
        (connectionDifferenceFib (I := I) g₁ g₀ x) n e K J) ^ 2 ≤ C₀ ^ 2 * G ^ 2 := by
    intro K J
    rw [fiberNormSqComponent_connectionDifferenceFib]
    set u : TangentSpace I x :=
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (e (J 0)) (e (J 1)) with hu_def
    have hcs := metric_inner_cauchy_schwarz_sq (I := I) (M := M) g₀ x (e (K 0)) u
    have hkk : g₀.inner x (e (K 0)) (e (K 0)) = 1 := by
      rw [horth (K 0) (K 0)]; simp
    rw [hkk, one_mul] at hcs
    have hsqrt := hpw g₁ T h hδ hδ0 hbound x (e (J 0)) (e (J 1))
    have hJ0 : g₀.inner x (e (J 0)) (e (J 0)) = 1 := by rw [horth (J 0) (J 0)]; simp
    have hJ1 : g₀.inner x (e (J 1)) (e (J 1)) = 1 := by rw [horth (J 1) (J 1)]; simp
    rw [hJ0, hJ1, Real.sqrt_one, mul_one, mul_one] at hsqrt
    have huu_nn : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have hsqrt_eq : Real.sqrt (g₀.inner x u u) ^ 2 = g₀.inner x u u :=
      Real.sq_sqrt huu_nn
    have hsqrt_nn : 0 ≤ Real.sqrt (g₀.inner x u u) := Real.sqrt_nonneg _
    have hsq_le : g₀.inner x u u ≤ (C₀ * G) ^ 2 := by
      rw [← hsqrt_eq]
      have := mul_self_le_mul_self hsqrt_nn hsqrt
      nlinarith only [this, hsqrt]
    calc (g₀.inner x (e (K 0)) u) ^ 2
        ≤ g₀.inner x u u := hcs
      _ ≤ (C₀ * G) ^ 2 := hsq_le
      _ = C₀ ^ 2 * G ^ 2 := by ring
  calc ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 2
          (connectionDifferenceFib (I := I) g₁ g₀ x) n e K J) ^ 2
      ≤ ∑ K : Fin 1 → Fin n, ∑ J : Fin 2 → Fin n, C₀ ^ 2 * G ^ 2 :=
        Finset.sum_le_sum (fun K _ => Finset.sum_le_sum (fun J _ => heach K J))
    _ = (Fintype.card (Fin 1 → Fin n) : ℝ) * (Fintype.card (Fin 2 → Fin n) : ℝ) *
        (C₀ ^ 2 * G ^ 2) := by
        rw [Finset.sum_const, Finset.sum_const]
        simp only [Finset.card_univ, nsmul_eq_mul]
        ring
    _ = (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) * C₀) ^ 2 * G ^ 2 := by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        rw [Fintype.card_fin, ← hnE]
        have hsq : Real.sqrt ((n : ℝ) ^ 3) ^ 2 = (n : ℝ) ^ 3 :=
          Real.sq_sqrt (by positivity)
        rw [mul_pow, hsq]
        push_cast
        ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
