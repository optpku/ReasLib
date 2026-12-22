/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Norm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.SymmetrizedReindexedCoefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.SingleSlotFiberNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ReindexingTermDecomposition

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_smul
    riemannianFiberNormSq_eq_sum_componentS_sq fiberNormSqComponent)
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem symmetricBilinearForm_of_tensorSymmetrization_eq_self (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) x v w =
      ccTensorBilinSymm (I := I) g₀ T x v w := by
  rw [ccTensorBilinSymm_apply, smoothCcTensorBilinForm_ccTensor02Symm, smoothCcTensorBilinForm_ccTensor02Symm,
    ccTensorBilinSymm_symm (I := I) g₀ T x w v, ccTensorBilinSymm_apply]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem fiberwiseOperatorNormBound_of_tensorSymmetrization (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ) :
    metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T)) δ := by
  intro x v w
  rw [symmetricBilinearForm_of_tensorSymmetrization_eq_self (I := I) (M := M) g₀ T x v w]
  exact hδ x v w

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothCcTensorBilinForm_ccTensor02Symm_symm (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) x v w =
      smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) x w v := by
  rw [smoothCcTensorBilinForm_ccTensor02Symm, smoothCcTensorBilinForm_ccTensor02Symm, ccTensorBilinSymm_symm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A bilinear form of operator norm at most δ has squared Hilbert–Schmidt
norm at most the dimension times δ². Evaluate each row on its own dual
vector to estimate its entire square sum at once. -/
theorem riemannianFiberNormSq_le_of_bilinearForm_bound
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (h : metricCauchySchwarzBound g (smoothCcTensorBilinForm g T) δ) (x : M) :
    riemannianFiberNormSq g 0 2 x (T.toSection x) ≤ (Module.finrank ℝ E : ℝ) * δ ^ 2 := by
  classical
  obtain ⟨n, e, _, hn, _, horth, hpars, _, hsum⟩ :=
    DifferentialGeometry.TensorMetric.exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) g 0 2 x
  have hcomp (i j : Fin n) :
      fiberNormSqComponent g x 0 2 (T.toSection x) n e default ![i, j] =
        smoothCcTensorBilinForm g T x (e i) (e j) := by
    rw [fiberNormSqComponent_eq_unitModel, ← unitModel_eq_ccTensorBilin]
    congr 1
    funext k
    fin_cases k <;> rfl
  rw [riemannianFiberNormSq_eq_sum_componentS_sq g x 2 e hsum _ default, Fintype.sum_fin_two]
  simp_rw [hcomp]
  have hrow (i : Fin n) :
      ∑ j, smoothCcTensorBilinForm g T x (e i) (e j) ^ 2 ≤ δ ^ 2 := by
    let c := fun j => smoothCcTensorBilinForm g T x (e i) (e j)
    let S := ∑ j, (c j) ^ 2
    let u : TangentSpace I x := ∑ j, c j • e j
    have hu (j : Fin n) : g.inner x (e j) u = c j := by
      simp [u, map_sum, map_smul, smul_eq_mul, horth]
    have hgu : g.inner x u u = S := by
      rw [← hpars u]
      simp only [hu, S]
    have hval : smoothCcTensorBilinForm g T x (e i) u = S := by
      simp only [u, map_sum, map_smul, smul_eq_mul, S, c, sq]
    have bound := h x (e i) u
    rw [hval, horth i i, ite_eq_left rfl, Real.sqrt_one, mul_one, hgu] at bound
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    change S ≤ δ ^ 2
    rcases hS.eq_or_lt with hz | hpos
    · exact hz.symm.le.trans (sq_nonneg δ)
    have hmul : Real.sqrt S * Real.sqrt S ≤ δ * Real.sqrt S := by
      rw [Real.mul_self_sqrt hS]
      exact (le_abs_self S).trans bound
    simpa only [Real.sq_sqrt hS] using
      pow_le_pow_left₀ (Real.sqrt_nonneg S)
        (le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr hpos)) 2
  refine (Finset.sum_le_sum fun i _ => hrow i).trans_eq ?_
  have hnE : n = Module.finrank ℝ E := hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hnE]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_tensorSymmetrization_le_finrank_mul_sq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (h : metricCauchySchwarzBound g (ccTensorBilinSymm g T) δ) (x : M) :
    riemannianFiberNormSq g 0 2 x ((ccTensor02Symm g T).toSection x) ≤
      (Module.finrank ℝ E : ℝ) * δ ^ 2 := by
  apply riemannianFiberNormSq_le_of_bilinearForm_bound
  intro y v w
  rw [smoothCcTensorBilinForm_ccTensor02Symm]
  exact h y v w

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- Component-count form of the estimate for products with a prescribed
dimension factor. No sign hypothesis on the bilinear bound is needed. -/
theorem riemannianFiberNormSq_tensorSymmetrization_le_finrank_sq_mul_sq
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (h : metricCauchySchwarzBound g (ccTensorBilinSymm g T) δ) (x : M) :
    riemannianFiberNormSq g 0 2 x ((ccTensor02Symm g T).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * δ ^ 2 := by
  refine (riemannianFiberNormSq_tensorSymmetrization_le_finrank_mul_sq g T h x).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg δ))
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Module.finrank ℝ E)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem riemannianFiberNormSq_ccTensor02Symm_zero_le_fibreSmall
    (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀0 : 0 ≤ δ₀)
    (T : SmoothCcTensor g₀ 0 2) {δ : ℝ} (hδ_le : δ ≤ δ₀) (hδ0 : 0 ≤ δ)
    (hbound : gFibreOpBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 2 x
        ((ccTensor02Symm (I := I) (M := M) g₀ T).toSection x) ≤
      ((Module.finrank ℝ E : ℝ) * δ₀) ^ 2 := by
  have h := riemannianFiberNormSq_tensorSymmetrization_le_finrank_sq_mul_sq g₀ T hbound x
  rw [mul_pow]
  refine le_trans h ?_
  have hδsq : δ ^ 2 ≤ δ₀ ^ 2 := (sq_le_sq₀ hδ0 hδ₀0).2 hδ_le
  exact mul_le_mul_of_nonneg_left hδsq (by positivity)

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_iteratedCovGrad_domDomCongrSection
    (g : SmoothRiemannianMetric I M) {s : ℕ} (σ : Equiv.Perm (Fin s))
    (T : SmoothCcTensor g 0 s) (k : ℕ) :
    ‖iteratedCovGrad g 0 s k (domDomCongrSection g σ T)‖ =
      ‖iteratedCovGrad g 0 s k T‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_integral_riemannianFiberNormSq, norm_sq_eq_integral_riemannianFiberNormSq]
  exact integral_congr_ae (Eventually.of_forall
    (riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection g σ T k))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Symmetrizing the first two slots is a contraction at every jet order,
pointwise before integration. -/
theorem riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (k : ℕ) (x : M) :
    riemannianFiberNormSq g 0 (2 + k) x
        ((iteratedCovGrad g 0 2 k (ccTensor02Symm g T)).toSection x) ≤
      riemannianFiberNormSq g 0 (2 + k) x ((iteratedCovGrad g 0 2 k T).toSection x) := by
  rw [iteratedCovGrad_ccTensor02Symm_eq, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_add, Pi.add_apply]
  refine (riemannianFiberNormSq_add_le g 0 (2 + k) x _ _).trans_eq ?_
  simp only [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    riemannianFiberNormSq_smul, riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection]
  ring

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem norm_iteratedCovGrad_tensorSymmetrization_pointwise_le
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (k : ℕ) (x : M) :
    let h : RiemannianBundle (fun y : M => TensorRSSpace 0 (2 + k) I y) :=
      tensorRSRiemannianBundle (I := I) g 0 (2 + k)
    let _hnorm : ∀ y : M, NormedAddCommGroup (TensorRSSpace 0 (2 + k) I y) :=
      fun y => (h.g.toCore y).toNormedAddCommGroupOfTopology
        (h.g.continuousAt y) (h.g.isVonNBounded y)
    ‖((iteratedCovGrad g 0 2 k (ccTensor02Symm g T)).toSection x :
        TensorRSSpace 0 (2 + k) I x)‖ ≤
      ‖((iteratedCovGrad g 0 2 k T).toSection x : TensorRSSpace 0 (2 + k) I x)‖ := by
  intro h hnorm
  have hsq := riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le g T k x
  rw [riemannianFiberNormSq_eq_bundle_norm_sq, riemannianFiberNormSq_eq_bundle_norm_sq] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_iteratedCovGrad_tensorSymmetrization_le
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2) (k : ℕ) :
    ‖iteratedCovGrad g 0 2 k (ccTensor02Symm g T)‖ ≤ ‖iteratedCovGrad g 0 2 k T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [one_mul] using norm_sq_le_of_riemannianFiberNormSq_le g
    (iteratedCovGrad g 0 2 k (ccTensor02Symm g T)) (iteratedCovGrad g 0 2 k T) (K := 1)
    (fun x => by
      rw [one_mul]
      exact riemannianFiberNormSq_iteratedCovGrad_tensorSymmetrization_le g T k x)

end DifferentialGeometry.Analysis.Spectral

end
