/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Heat.Smoothing.Regularity.ClosedManifold
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Counting.Weyl
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Semigroup.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.ScalarPath
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.WeylBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Bundle.PartialMfderiv.Basic
import ReasLib.Analysis.Calculus.ParametricIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Heat.Semigroup.Mass
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Spectral.Plancherel
import ReasLib.Analysis.InnerProductSpace.HeatSemigroup.Power
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.EigenBasis
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Scalar.TensorBasis
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Comparison
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.HeatPotential.Strong
import ReasLib.Geometry.DifferentialGeometry.Analysis.Heat.Smoothing.Scalar.MildSolution
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.Harnack.LiYauHarnack
import ReasLib.MeasureTheory.Integral.Countable

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace HeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.Spectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.TensorRSRiemannianBundle

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance completeSpaceE : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance tensorRSModelNormedAddCommGroupLocal (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance tensorRSModelNormedSpaceLocal (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance tensorRSBundleTopologyLocal (r s : ℕ) :
    TopologicalSpace (TotalSpace (TensorRSModel r s ℝ E)
      (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance tensorRSBundleFiberLocal (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

noncomputable def scalarHeatCoeff
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (i : TensorEigenIdx g 0 0) (t : ℝ) : ℝ :=
  Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
    tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) u₀ i

noncomputable def scalarHeatFlowTensor
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g) : ℝ → M → ℝ :=
  fun t x => scalarSpecSum (I := I) (M := M) g
    (fun i s => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x

noncomputable def scalarHeatFlow
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) : ℝ → M → ℝ :=
  scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm u₀)

theorem laplacianOp_scalarEigenFunctionLp
    (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0) :
    laplacianOp (I := I) (M := M) g
        ⟨smoothToH1Compl (I := I) (M := M) g (scalarEigenFunction g i),
          smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (scalarEigenFunction g i)⟩ =
      (-TensorEigenIdx.lambda (I := I) (M := M) i) • scalarEigenFunctionLp g i := by
  rw [laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian]
  rw [scalarEigenFunction_laplacian_eq]
  rfl

theorem heatSemigroup_apply_scalarEigenFunctionLp
    (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0)
    {t : ℝ} (ht : 0 ≤ t) :
    heatSemigroup (I := I) (M := M) g t (scalarEigenFunctionLp g i) =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) •
        scalarEigenFunctionLp g i := by
  classical
  set w := scalarEigenFunctionLp g i
  set b := resolventHilbertEigenbasisSigma (I := I) (M := M) g
  let hw_h : laplacianDomain (I := I) (M := M) g :=
    ⟨smoothToH1Compl (I := I) (M := M) g (scalarEigenFunction g i),
      smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) (scalarEigenFunction g i)⟩
  have hH1 : H1ComplToLp (I := I) (M := M) g (hw_h : H1Compl g) = w := by
    change H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g (scalarEigenFunction g i)) = w
    rw [H1ComplToLp_smoothToH1Compl]
    rfl
  have hcoeff (j : EigenIdx (I := I) (M := M) g) :
      Real.exp (-(EigenIdx.lambda (I := I) (M := M) j) * t) * ⟪b j, w⟫_ℝ =
        Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * ⟪b j, w⟫_ℝ := by
    by_cases hj : EigenIdx.lambda (I := I) (M := M) j =
        TensorEigenIdx.lambda (I := I) (M := M) i
    · rw [hj]
    · have hzero : ⟪b j, w⟫_ℝ = 0 := by
        have hinner_lap := laplacianOp_inner_eigenbasis (I := I) (M := M) g hw_h j
        have h1 : ⟪b j, laplacianOp (I := I) (M := M) g hw_h⟫_ℝ =
            -EigenIdx.lambda (I := I) (M := M) j * ⟪b j, w⟫_ℝ := by
          rw [hinner_lap, hH1]
        have h2 : ⟪b j, laplacianOp (I := I) (M := M) g hw_h⟫_ℝ =
            -TensorEigenIdx.lambda (I := I) (M := M) i * ⟪b j, w⟫_ℝ := by
          change ⟪b j, laplacianOp (I := I) (M := M) g
              ⟨smoothToH1Compl (I := I) (M := M) g (scalarEigenFunction g i),
                smoothToH1Compl_mem_laplacianDomain (I := I) (M := M)
                  (scalarEigenFunction g i)⟩⟫_ℝ =
            -TensorEigenIdx.lambda (I := I) (M := M) i * ⟪b j, w⟫_ℝ
          rw [laplacianOp_scalarEigenFunctionLp (I := I) (M := M) g i]
          simp [inner_smul_right, w]
        have hsub : (EigenIdx.lambda (I := I) (M := M) j -
            TensorEigenIdx.lambda (I := I) (M := M) i) * ⟪b j, w⟫_ℝ = 0 := by
          nlinarith only [h1, h2]
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hj)
      simp [hzero]
  apply b.ext_inner
  intro j
  have hm : ⟪b j, heatSemigroup g t w⟫_ℝ =
      Real.exp (-EigenIdx.lambda j * t) * ⟪b j, w⟫_ℝ :=
    b.heatSemigroup_inner_apply (fun k => EigenIdx.lambda_nonneg k) ht w j
  rw [hm, inner_smul_right, hcoeff]

theorem scalarEigenFunctionLp_eigenfunctional
    (g : SmoothRiemannianMetric I M) (i : TensorEigenIdx g 0 0) :
    (heatSemigroup g).IsEigenfunctional (innerSL (𝕜 := ℝ) (scalarEigenFunctionLp g i))
      (TensorEigenIdx.lambda i) :=
  Parabolic.eigenfunctional_inner_of_isSelfAdjoint (heatSemigroup g)
    (heatSemigroup_isSelfAdjoint g) (fun _ ht => heatSemigroup_apply_scalarEigenFunctionLp g i ht)

/-- The type (0,0) tensor modes diagonalize the classical scalar Laplacian. -/
theorem inner_scalarEigenFunctionLp_laplacian
    (g : SmoothRiemannianMetric I M) (u : SmoothScalar g) (i : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g i, smoothToLp g u.laplacian⟫_ℝ =
      -TensorEigenIdx.lambda i * ⟪scalarEigenFunctionLp g i, smoothToLp g u⟫_ℝ := by
  have h := laplacianOp_symmetric g
    ⟨smoothToH1Compl g (scalarEigenFunction g i),
      smoothToH1Compl_mem_laplacianDomain (scalarEigenFunction g i)⟩
    ⟨smoothToH1Compl g u, smoothToH1Compl_mem_laplacianDomain u⟩
  dsimp only at h
  rw [H1ComplToLp_smoothToH1Compl, H1ComplToLp_smoothToH1Compl,
    laplacianOp_scalarEigenFunctionLp, laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian,
    real_inner_smul_left] at h
  exact h

/-- Reconstruct a smooth function directly from its scalar Fourier coefficients. -/
theorem scalarSpecSum_eq_of_smooth (g : SmoothRiemannianMetric I M)
    (c : TensorEigenIdx g 0 0 → ℝ → ℝ) (u : SmoothScalar g) (t : ℝ)
    (hc : ∀ i, c i t = ⟪scalarEigenFunctionLp g i, smoothToLp g u⟫_ℝ) (x : M) :
    scalarSpecSum g c t x = u.toFun x := by
  have h := congrFun (scalarSpec_cc g (scalarCcLift g u)) x
  have hu := congrFun (congrArg SmoothScalar.toFun (scalar0Cc_scalarCcLift g u)) x
  refine Eq.trans ?_ (h.trans hu)
  unfold scalarSpecSum
  exact tsum_congr fun i => congrArg (· * _) ((hc i).trans (inner_scalarEigenFunctionLp_smooth g u i))

theorem tensor00ScalarL2Equiv_tensorHeatSemigroup
    (g : SmoothRiemannianMetric I M) {t : ℝ} (ht : 0 ≤ t) (U : TensorL2 0 0 g) :
    tensor00ScalarL2Equiv g (tensorHeatSemigroup g 0 0 t U) =
      heatSemigroup (I := I) (M := M) g t (tensor00ScalarL2Equiv g U) := by
  apply ext_scalarEigenFunctionLp g
  intro i
  have hm := (scalarEigenFunctionLp_eigenfunctional g i) t ht (tensor00ScalarL2Equiv g U)
  simp only [innerSL_apply_apply, inner_scalarEigenFunctionLp_equiv] at hm
  rw [hm, inner_scalarEigenFunctionLp_equiv, tensorL2Coeff_eq_inner, tensorL2Coeff_eq_inner]
  exact tensorHeatSemigroup_inner_eigenbasis g 0 0 ht U i

theorem scalarHeatCoeff_iteratedDeriv
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (i : TensorEigenIdx g 0 0) (t : ℝ) (j : ℕ) :
    iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t =
      (-TensorEigenIdx.lambda (I := I) (M := M) i) ^ j *
        scalarHeatCoeff (I := I) (M := M) g u₀ i t := by
  let lam : ℝ := TensorEigenIdx.lambda (I := I) (M := M) i
  let d : ℝ := tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) u₀ i
  have hfun : (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) =
      fun s : ℝ => Real.exp ((-lam) * s) * d := by
    funext s
    rfl
  have hmain : iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t =
      (-lam) ^ j * (Real.exp ((-lam) * t) * d) := by
    rw [hfun]
    rw [iteratedDeriv_mul_const_field]
    rw [iteratedDeriv_exp_const_mul]
    ring
  simpa [scalarHeatCoeff] using hmain

theorem scalarHeatCoeff_deriv
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (i : TensorEigenIdx g 0 0) (t : ℝ) :
    deriv (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t =
      -TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i t := by
  have h1 : deriv (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t =
      iteratedDeriv 1 (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t :=
    congrFun (iteratedDeriv_one (f := fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s)).symm t
  have h2 : iteratedDeriv 1 (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t =
      -TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i t := by
    simpa using scalarHeatCoeff_iteratedDeriv (I := I) (M := M) g u₀ i t 1
  exact h1.trans h2

private theorem scalarHeatCoeff_hasDerivAt
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (i : TensorEigenIdx g 0 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s)
      (-TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i t) t := by
  have hcd : ContDiff ℝ ∞ (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) := by
    dsimp [scalarHeatCoeff]
    exact (Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_id) : ContDiff ℝ ∞
        (fun s : ℝ => -TensorEigenIdx.lambda (I := I) (M := M) i * s))).mul
      contDiff_const
  exact ((hcd.differentiable (by norm_num) t).hasDerivAt).congr_deriv
    (scalarHeatCoeff_deriv (I := I) (M := M) g u₀ i t)

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_pow_mul_exp_neg_mul_bddAbove (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → x ^ n * Real.exp (-(2 * a * x)) ≤ M := by
  exact ⟨(n / (2 * a) : ℝ) ^ n * Real.exp (-(n : ℝ)), by positivity,
    fun x hx => Real.pow_mul_exp_neg_mul_le n (by positivity) hx⟩

omit [NeZero (Module.finrank ℝ E)] in
private lemma exists_pow_add_mul_exp_neg_mul_bddAbove (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ n * Real.exp (-(2 * a * x)) ≤ M := by
  obtain ⟨B, hB, hle⟩ := exists_pow_mul_exp_neg_mul_bddAbove a ha n
  refine ⟨B * Real.exp (2 * a), by positivity, fun x hx => ?_⟩
  have h := mul_le_mul_of_nonneg_right (hle (1 + x) (by positivity)) (Real.exp_pos (2 * a)).le
  rw [mul_assoc, ← Real.exp_add, show -(2 * a * (1 + x)) + 2 * a = -(2 * a * x) by ring] at h
  exact h

private lemma scalarHeatCoeff_deriv_sq
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (i : TensorEigenIdx g 0 0) (t : ℝ) (j : ℕ) :
    (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2 =
      TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
        Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
        (tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) u₀ i) ^ 2 := by
  classical
  set lam : ℝ := TensorEigenIdx.lambda (I := I) (M := M) i
  set d : ℝ := tensorL2Coeff (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) u₀ i
  have hfun : (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) =
      fun s : ℝ => Real.exp ((-lam) * s) * d := by
    funext s
    rfl
  have hpow : ((-lam) ^ j) ^ 2 = lam ^ (2 * j) := by
    rw [show ((-lam) ^ j) ^ 2 = (-lam) ^ (2 * j) by
      rw [← pow_mul]
      ring_nf]
    rw [show (-lam) ^ (2 * j) = ((-lam) ^ 2) ^ j by
      rw [pow_mul]]
    rw [neg_sq]
    rw [← pow_mul]
  have hmain :
      (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2 =
        lam ^ (2 * j) * Real.exp (-(2 * lam * t)) * d ^ 2 := by
    rw [hfun]
    rw [iteratedDeriv_mul_const_field]
    rw [iteratedDeriv_exp_const_mul]
    change ((-lam) ^ j * Real.exp ((-lam) * t) * d) ^ 2 =
        lam ^ (2 * j) * Real.exp (-(2 * lam * t)) * d ^ 2
    have hexp : (Real.exp ((-lam) * t)) ^ 2 = Real.exp (-(2 * lam * t)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    calc
      ((-lam) ^ j * Real.exp ((-lam) * t) * d) ^ 2
          = ((-lam) ^ j) ^ 2 * (Real.exp ((-lam) * t)) ^ 2 * d ^ 2 := by
              rw [mul_pow, mul_pow]
      _ = lam ^ (2 * j) * (Real.exp ((-lam) * t)) ^ 2 * d ^ 2 := by
              rw [hpow]
      _ = lam ^ (2 * j) * Real.exp (-(2 * lam * t)) * d ^ 2 := by
              rw [hexp]
  simp [hmain]

private lemma scalarHeatCoeff_weighted_deriv_sq_le
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    {a b : ℝ} (ha : 0 < a) (j m : ℕ) :
    ∃ C : TensorEigenIdx g 0 0 → ℝ, Summable C ∧
      ∀ i t, t ∈ Set.Icc a b →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2 ≤
          C i := by
  classical
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0
  let N : ℕ := m + 2 * j
  obtain ⟨CM, hCM0, hbdd⟩ := exists_pow_add_mul_exp_neg_mul_bddAbove a ha N
  refine ⟨fun i => CM * (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2, ?_, ?_⟩
  · exact Summable.mul_left CM (tensorL2Coeff_summable_sq hc u₀)
  · intro i t ht
    have hlam0 : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
      tensor_lambda_nonneg (I := I) (M := M) i
    have ht_le : a ≤ t := (Set.mem_Icc.mp ht).1
    have hexp : Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) ≤
        Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) := by
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hb := hbdd (TensorEigenIdx.lambda (I := I) (M := M) i) hlam0
    have hbase_pos : 0 < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
      linarith [hlam0]
    have hb2 : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N : ℝ) *
          Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) ≤ CM := by
      simpa [Real.rpow_natCast] using hb
    have hle0 : TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) ≤
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) := by
      exact pow_le_pow_left₀ hlam0 (by linarith) (2 * j)
    have hw : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) =
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) := rfl
    have hprod :
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) =
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N : ℝ) := by
      rw [← Real.rpow_natCast (1 + TensorEigenIdx.lambda (I := I) (M := M) i) (2 * j)]
      rw [← Real.rpow_add hbase_pos]
      congr 1
      norm_num [N]
    have hd2 : 0 ≤ (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := sq_nonneg _
    have hw0 : 0 ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) :=
      tensorSobolevWeight_nonneg (I := I) (M := M) i (m : ℝ)
    have hexp_arg : -(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a) =
        -(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i) := by ring
    have hmain :
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
              Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
              (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) ≤
          CM * (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by
      calc
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
              Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
              (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2)
            ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
                ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                  Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                  (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) := by
              have h1 :
                  TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
                      Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                      (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 ≤
                    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                      Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                      (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle0 (Real.exp_pos _).le) hd2
              exact mul_le_mul_of_nonneg_left h1 hw0
        _ ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
                ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                  Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) *
                  (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) := by
              have h02 : 0 ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                  (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by positivity
              have hleq :
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                    Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                    (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 ≤
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                    Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) *
                    (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by
                calc
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                      Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                      (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2
                      = (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                          (Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                            (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) := by ring
                  _ ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                          (Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) *
                            (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) := by
                        exact mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_right hexp hd2) (by positivity)
                  _ = (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) *
                          Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) *
                          (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by ring
              exact mul_le_mul_of_nonneg_left hleq hw0
        _ = (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N : ℝ) *
              Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) *
              (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by
              rw [hw]
              have hx :
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
                    (((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j)) *
                      Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) *
                      (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) =
                  ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
                    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j)) *
                    (Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) *
                      (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) := by ring
              rw [hx, hprod]
              have heqexp : Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * a)) =
                  Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) := by
                rw [hexp_arg]
              rw [heqexp]
              ring_nf
        _ ≤ CM * (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by
              exact mul_le_mul_of_nonneg_right hb2 hd2
    calc
      tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2
          = tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
              (TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
                Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2) := by
            rw [scalarHeatCoeff_deriv_sq]
      _ ≤ CM * (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2 := by
              exact hmain
theorem scalarHeatCoeff_contDiff
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (i : TensorEigenIdx g 0 0) (N : ℕ∞) :
    ContDiff ℝ N (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) := by
  have hlin : ContDiff ℝ N
      (fun s : ℝ => -TensorEigenIdx.lambda (I := I) (M := M) i * s) :=
    contDiff_const.mul contDiff_id
  have hexp : ContDiff ℝ N
      (fun s : ℝ => Real.exp (-TensorEigenIdx.lambda (I := I) (M := M) i * s)) :=
    Real.contDiff_exp.comp hlin
  dsimp [scalarHeatCoeff]
  exact hexp.mul contDiff_const

theorem scalarHeatFlowTensor_contMDiffOn
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (N : ℕ)
      (fun q : ℝ × M => scalarHeatFlowTensor g u₀ q.1 q.2)
      (Set.Icc a b ×ˢ Set.univ) := by
  rw [show (fun q : ℝ × M ↦ scalarHeatFlowTensor g u₀ q.1 q.2) =
    (fun q : ℝ × M ↦ scalarSpecSum (I := I) (M := M) g
      (fun i s ↦ scalarHeatCoeff (I := I) (M := M) g u₀ i s) q.1 q.2) by rfl]
  exact scalar_path_recon (I := I) (M := M) g htail hab N
    (fun i s => scalarHeatCoeff (I := I) (M := M) g u₀ i s)
    (U := Set.univ) (by exact isOpen_univ) (by intro t ht; trivial)
    (fun i => (scalarHeatCoeff_contDiff (I := I) (M := M) g u₀ i (N : ℕ∞)).contDiffOn)
    (fun j hj m => scalarHeatCoeff_weighted_deriv_sq_le (I := I) (M := M) g u₀ ha j m)

theorem scalarHeatFlowTensor_contMDiffOn_top
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarHeatFlowTensor g u₀ q.1 q.2)
      (Set.Icc a b ×ˢ Set.univ) := by
  rw [contMDiffOn_infty]
  intro n
  exact scalarHeatFlowTensor_contMDiffOn (I := I) (M := M) g u₀ htail hab ha n

omit [NeZero (Module.finrank ℝ E)] in
private lemma exp_sq_eq (a : ℝ) : (Real.exp a) ^ 2 = Real.exp (2 * a) := by
  rw [← Real.exp_nat_mul a 2]
  congr 1

omit [NeZero (Module.finrank ℝ E)] in
private lemma rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast (x ^ y) 2]
  exact (Real.rpow_mul hx y (2 : ℝ)).symm.trans (by
    congr 1
    ring)

theorem scalarHeatFlowTensor_slice_contMDiff
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => scalarHeatFlowTensor g u₀ t x) := by
  classical
  let a' : ℝ := a / 2
  let b' : ℝ := b + 1
  have ha' : 0 < a' := by
    dsimp [a']
    positivity
  have hab' : a' < b' := by
    dsimp [a', b']
    linarith
  have ht_int : t ∈ Set.Ioo a' b' := by
    have ht1 : a ≤ t := (Set.mem_Icc.mp ht).1
    have ht2 : t ≤ b := (Set.mem_Icc.mp ht).2
    dsimp [a', b']
    constructor <;> linarith
  have hjoint := scalarHeatFlowTensor_contMDiffOn_top (I := I) (M := M) g u₀ htail hab' ha'
  have hjoint' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarHeatFlowTensor g u₀ q.1 q.2)
      (Set.Ioo a' b' ×ˢ Set.univ) :=
    hjoint.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)
  intro x
  have hq : (t, x) ∈ interior (Set.Ioo a' b' ×ˢ Set.univ) := by
    rw [(isOpen_Ioo.prod isOpen_univ).interior_eq]
    exact ⟨ht_int, Set.mem_univ x⟩
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarHeatFlowTensor g u₀ q.1 q.2) (t, x) :=
    hjoint'.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht_int, Set.mem_univ x⟩)
  have hslice_map : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (t, y)) x := by
    exact ContMDiffAt.prodMk (contMDiffAt_const (c := t) (x := x)) (contMDiffAt_id (x := x))
  exact ContMDiffAt.comp (x := x)
    (f := fun y : M => (t, y))
    (g := fun q : ℝ × M => scalarHeatFlowTensor g u₀ q.1 q.2)
    (hg := hat) (hf := hslice_map)

noncomputable def scalarHeatFlowSliceTensor
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : SmoothScalar g :=
  ⟨fun x => scalarHeatFlowTensor g u₀ t x,
    scalarHeatFlowTensor_slice_contMDiff (I := I) (M := M) g u₀ htail hab ha ht⟩

noncomputable def scalarHeatFlowSlice
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : SmoothScalar g :=
  scalarHeatFlowSliceTensor g ((tensor00ScalarL2Equiv g).symm u₀)
    (scalar_eigen_tail (I := I) (M := M) g) hab ha ht

omit [NeZero (Module.finrank ℝ E)] in
private lemma nat_add_neg_self (N q : ℕ) : (((N + q : ℕ) : ℝ) + (-(q : ℝ))) = (N : ℝ) := by
  push_cast
  ring

omit [NeZero (Module.finrank ℝ E)] in
private lemma summable_exp_mul_pow
    (g : SmoothRiemannianMetric I M) (htail : EigenvalueTailSummable g 0 0) (N : ℕ)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Summable (fun i : TensorEigenIdx g 0 0 =>
      Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N) := by
  classical
  obtain ⟨p, hp, htail_s⟩ := htail
  set q : ℕ := Nat.ceil p
  have hp_le : p ≤ (q : ℝ) := by
    dsimp [q]
    exact_mod_cast Nat.le_ceil p
  have htail_q : Summable (fun i : TensorEigenIdx g 0 0 =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun i => Real.rpow_nonneg
        (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (-(q : ℝ))) ?_ htail_s
    intro i
    exact Real.rpow_le_rpow_of_exponent_le
      (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (neg_le_neg hp_le)
  obtain ⟨C, hC0, hbdd⟩ := exists_pow_add_mul_exp_neg_mul_bddAbove a ha (N + q)
  have hnonneg : ∀ i : TensorEigenIdx g 0 0,
      0 ≤ Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N :=
    fun i => mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) N)
  have hle : ∀ i : TensorEigenIdx g 0 0,
      Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N ≤
        C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
    intro i
    have hlam0 : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
      tensor_lambda_nonneg (I := I) (M := M) i
    have hb := hbdd (TensorEigenIdx.lambda (I := I) (M := M) i) hlam0
    have hpos1 : 0 < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
      linarith
    have hexp_le : Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) ≤
        Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) := by
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hpow : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N + q) *
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) =
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N := by
      have hExp : (-(q : ℝ) + ((N + q : ℕ) : ℝ)) = (N : ℝ) := by
        push_cast
        ring
      calc
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N + q) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) =
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N + q) := by
          rw [mul_comm]
        _ = (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
              (-(q : ℝ) + ((N + q : ℕ) : ℝ)) := by
          rw [← Real.rpow_add_natCast (ne_of_gt hpos1) (-(q : ℝ)) (N + q)]
        _ = (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N : ℝ) := by
          rw [hExp]
        _ = (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N := by
          rw [Real.rpow_natCast]
    have hstep1 :
        Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N ≤
          Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N := by
      exact mul_le_mul_of_nonneg_right hexp_le (pow_nonneg (by linarith) N)
    have hstep2 :
        Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N =
          Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) *
            ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N + q) *
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ))) := by
      rw [hpow]
    have hstep3 :
        Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i)) *
            ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N + q) *
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ))) =
          ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N + q) *
            Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i))) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
      ring
    have hstep4 :
        ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (N + q) *
            Real.exp (-(2 * a * TensorEigenIdx.lambda (I := I) (M := M) i))) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) ≤
          C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
      exact mul_le_mul_of_nonneg_right hb
        (Real.rpow_nonneg (by linarith) (-(q : ℝ)))
    exact le_trans hstep1 (le_trans hstep2.le (le_trans hstep3.le hstep4))
  have hsum_maj : Summable (fun i : TensorEigenIdx g 0 0 =>
      C * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ))) :=
    htail_q.mul_left C
  exact Summable.of_norm_bounded hsum_maj (fun i => by
      rw [Real.norm_eq_abs]
      rw [abs_of_nonneg (hnonneg i)]
      exact hle i)

private lemma summable_abs_scalarHeatCoeff_mul_hsWeight
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Summable (fun i : TensorEigenIdx g 0 0 =>
      |scalarHeatCoeff (I := I) (M := M) g u₀ i t| *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
          (((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) / 2)) := by
  classical
  let N₀ : ℕ := Module.finrank ℝ E / 2 + 1
  let σ : ℝ := (N₀ : ℝ)
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0
  let d : TensorEigenIdx g 0 0 → ℝ := fun i =>
    tensorL2Coeff (I := I) (M := M) hc u₀ i
  let w : TensorEigenIdx g 0 0 → ℝ := fun i =>
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2)
  have hw2_sq (i : TensorEigenIdx g 0 0) : (w i) ^ 2 =
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ σ := by
    dsimp [w]
    rw [rpow_sq_eq (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (σ / 2)]
    congr 1
    ring
  have hd2 : Summable (fun i : TensorEigenIdx g 0 0 => (d i) ^ 2) := by
    change Summable (fun i : TensorEigenIdx g 0 0 =>
      (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2)
    exact tensorL2Coeff_summable_sq (I := I) (M := M) hc u₀
  have hw2 : Summable (fun i : TensorEigenIdx g 0 0 =>
      Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) * (w i) ^ 2) := by
    have hsum := summable_exp_mul_pow (I := I) (M := M) g htail N₀ ha hat
    exact Summable.congr hsum (fun i => by
      rw [hw2_sq i]
      congr 1
      dsimp [σ]
      rw [Real.rpow_natCast])
  have hsum2 : Summable (fun i : TensorEigenIdx g 0 0 =>
      ((d i) ^ 2 + Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
        (w i) ^ 2) / 2) :=
    (hd2.add hw2).div_const 2
  have hAMGM (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith only [sq_nonneg (a - b)]
  have hc_abs (i : TensorEigenIdx g 0 0) :
      |scalarHeatCoeff (I := I) (M := M) g u₀ i t| =
        Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * |d i| := by
    unfold scalarHeatCoeff
    rw [abs_mul]
    rw [abs_of_nonneg (Real.exp_pos _).le]
  have hmain (i : TensorEigenIdx g 0 0) :
      |scalarHeatCoeff (I := I) (M := M) g u₀ i t| * w i ≤
        ((d i) ^ 2 + Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
          (w i) ^ 2) / 2 := by
    calc
      |scalarHeatCoeff (I := I) (M := M) g u₀ i t| * w i
          = (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * |d i|) * w i := by
            rw [hc_abs]
      _ = |d i| * (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * w i) := by
            ring
      _ ≤ (|d i| ^ 2 +
            (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * w i) ^ 2) / 2 := by
            exact hAMGM |d i| (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * w i)
      _ = ((d i) ^ 2 + Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
            (w i) ^ 2) / 2 := by
            congr 1
            rw [sq_abs]
            rw [mul_pow, exp_sq_eq]
            congr 1
            ring_nf
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
      (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (σ / 2)))
    hmain hsum2

private lemma scalarSpecCoeff_eq_inner
    (g : SmoothRiemannianMetric I M)
    (c : TensorEigenIdx g 0 0 → ℝ)
    (slice : SmoothScalar g)
    (hslice : ∀ x : M, slice.toFun x =
      ∑' i : TensorEigenIdx g 0 0, c i * (scalarEigenFunction g i).toFun x)
    (hc_sum : Summable (fun i : TensorEigenIdx g 0 0 =>
      |c i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
        (((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) / 2)))
    (j : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g j, smoothToLp (I := I) (M := M) g slice⟫_ℝ = c j := by
  classical
  let σ : ℝ := ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ)
  let φj : SmoothScalar g := scalarEigenFunction g j
  set μ := riemannianVolumeMeasure (I := I) (M := M) g
  have : MeasureTheory.IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let F : TensorEigenIdx g 0 0 → M → ℝ := fun i x =>
    c i * (φj.toFun x * (scalarEigenFunction g i).toFun x)
  have hF_cont (i : TensorEigenIdx g 0 0) : Continuous (F i) := by
    dsimp [F]
    exact (continuous_const.mul
      ((φj.smooth.continuous).mul (scalarEigenFunction g i).smooth.continuous))
  obtain ⟨C, _, hφ⟩ := scalarEigenFunction_abs_le g
  let : Countable (TensorEigenIdx g 0 0) :=
    Parabolic.MaximalRegularity.countable_tensorEigenIdx (tensorResolventL2_isCompactOperator g 0 0)
  have hg : Integrable (fun x => C * |φj.toFun x|) μ :=
    ((continuous_const.mul φj.smooth.continuous.abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hsum : HasSum (fun i => ∫ x, F i x ∂μ) (∫ x, ∑' i, F i x ∂μ) := by
    refine hasSum_integral_of_norm_le_mul (f := F)
      (fun i => (hF_cont i).aestronglyMeasurable) hc_sum hg ?_
    intro i
    filter_upwards with x
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hφ i x) (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
    ring
  have horth (i : TensorEigenIdx g 0 0) :
      ∫ x : M, φj.toFun x * (scalarEigenFunction g i).toFun x ∂μ =
        if i = j then (1 : ℝ) else 0 := by
    rw [← smoothToLp_inner_eq_integral_mul g φj (scalarEigenFunction g i)]
    change ⟪scalarEigenFunctionLp g j, scalarEigenFunctionLp g i⟫_ℝ = _
    rw [← scalarTensorBasis_apply, ← scalarTensorBasis_apply, real_inner_comm]
    exact orthonormal_iff_ite.mp (scalarTensorBasis g).orthonormal i j
  have hsum_eq : (∫ x, ∑' i, F i x ∂μ) = c j := by
    rw [← hsum.tsum_eq, tsum_eq_single j]
    · simp [F, integral_const_mul, horth]
    · intro i hi
      simp [F, integral_const_mul, horth, hi]
  change ⟪smoothToLp g φj, smoothToLp g slice⟫_ℝ = _
  rw [smoothToLp_inner_eq_integral_mul, ← hsum_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [hslice x, ← tsum_mul_left]
  exact tsum_congr fun i => by dsimp [F]; ring

theorem scalarHeatCoeff_eq_inner_slice
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (j : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g j,
        smoothToLp (I := I) (M := M) g (scalarHeatFlowSliceTensor g u₀ htail hab ha ht)⟫_ℝ =
      scalarHeatCoeff (I := I) (M := M) g u₀ j t := by
  classical
  let c : TensorEigenIdx g 0 0 → ℝ := fun i => scalarHeatCoeff (I := I) (M := M) g u₀ i t
  let slice : SmoothScalar g := scalarHeatFlowSliceTensor g u₀ htail hab ha ht
  have hslice (x : M) : slice.toFun x =
      ∑' i : TensorEigenIdx g 0 0, c i * (scalarEigenFunction g i).toFun x := by
    dsimp [slice, scalarHeatFlowSliceTensor, scalarHeatFlowTensor, c]
    unfold scalarSpecSum
    rfl
  exact scalarSpecCoeff_eq_inner g c slice hslice
    (summable_abs_scalarHeatCoeff_mul_hsWeight g u₀ htail ha ht.1) j

theorem scalarHeatCoeff_eq_inner_heatSemigroup
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    {t : ℝ} (ht : 0 ≤ t) (j : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g j,
        heatSemigroup (I := I) (M := M) g t (tensor00ScalarL2Equiv g u₀)⟫_ℝ =
      scalarHeatCoeff (I := I) (M := M) g u₀ j t := by
  have hm := (scalarEigenFunctionLp_eigenfunctional g j) t ht (tensor00ScalarL2Equiv g u₀)
  simpa only [innerSL_apply_apply, inner_scalarEigenFunctionLp_equiv, scalarHeatCoeff] using hm

theorem scalarHeatFlowSliceTensor_toL2_eq_heatSemigroup
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    smoothToLp (I := I) (M := M) g (scalarHeatFlowSliceTensor g u₀ htail hab ha ht) =
      heatSemigroup (I := I) (M := M) g t (tensor00ScalarL2Equiv g u₀) := by
  classical
  have ht0 : 0 ≤ t := le_trans (le_of_lt ha) (Set.mem_Icc.mp ht).1
  apply ext_scalarEigenFunctionLp g
  intro i
  rw [scalarHeatCoeff_eq_inner_slice g u₀ htail hab ha ht i,
    scalarHeatCoeff_eq_inner_heatSemigroup g u₀ ht0 i]

theorem scalarHeatFlowTensor_hasDerivAt
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) (x : M) :
    HasDerivAt (fun s : ℝ => scalarHeatFlowTensor g u₀ s x)
      (scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x) t := by
  classical
  have htIcc : t ∈ Set.Icc a b :=
    Set.mem_Icc.mpr ⟨(Set.mem_Ioo.mp ht).1.le, (Set.mem_Ioo.mp ht).2.le⟩
  have hU : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro s hs
    exact lt_of_lt_of_le ha (Set.mem_Icc.mp hs).1
  have hc (i : TensorEigenIdx g 0 0) :
      ContDiffOn ℝ (1 : ℕ) (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s)
        (Set.Ioi (0 : ℝ)) := by
    exact (scalarHeatCoeff_contDiff (I := I) (M := M) g u₀ i (1 : ℕ∞)).contDiffOn
  have hmass : ∀ j : ℕ, j ≤ 1 → ∀ m : ℕ,
      ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
        ∀ i t', t' ∈ Set.Icc a b →
          tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t') ^ 2 ≤
              Cm i := by
    intro j hj m
    exact scalarHeatCoeff_weighted_deriv_sq_le (I := I) (M := M) g u₀ ha j m
  have hd1 := scalarSpec_d1 (I := I) (M := M) g htail hab
    (fun i s => scalarHeatCoeff (I := I) (M := M) g u₀ i s)
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))) (U := Set.Ioi (0 : ℝ)) hU
    hc hmass x htIcc
  have hd1' : HasDerivWithinAt (fun s : ℝ => scalarHeatFlowTensor g u₀ s x)
      (scalarSpecSum (I := I) (M := M) g
        (fun i s => deriv (fun r : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i r) s) t x)
      (Set.Icc a b) t := by
    simpa [scalarHeatFlowTensor] using hd1
  have hderiv_sum :
      scalarSpecSum (I := I) (M := M) g
        (fun i s => deriv (fun r : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i r) s) t x =
      scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x := by
    unfold scalarSpecSum
    apply tsum_congr
    intro i
    congr 1
    exact scalarHeatCoeff_deriv (I := I) (M := M) g u₀ i t
  have hd2 : HasDerivWithinAt (fun s : ℝ => scalarHeatFlowTensor g u₀ s x)
      (scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x)
      (Set.Icc a b) t := by
    simpa [hderiv_sum] using hd1'
  exact hd2.hasDerivAt (Icc_mem_nhds (Set.mem_Ioo.mp ht).1 (Set.mem_Ioo.mp ht).2)

private lemma summable_abs_scalarHeatCoeff_lambda_mul_hsWeight
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) :
    Summable (fun i : TensorEigenIdx g 0 0 =>
      |TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i t| *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
          (((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) / 2)) := by
  classical
  let N₀ : ℕ := Module.finrank ℝ E / 2 + 1
  let σ : ℝ := (N₀ : ℝ)
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0
  let d : TensorEigenIdx g 0 0 → ℝ := fun i =>
    tensorL2Coeff (I := I) (M := M) hc u₀ i
  let w : TensorEigenIdx g 0 0 → ℝ := fun i =>
    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2)
  let A : TensorEigenIdx g 0 0 → ℝ := fun i =>
    TensorEigenIdx.lambda (I := I) (M := M) i *
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t) / 2) * |d i|
  let B : TensorEigenIdx g 0 0 → ℝ := fun i =>
    Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t) / 2) * w i
  have htpos : 0 < t := lt_of_lt_of_le ha hat
  have hhalf : 0 < t / 2 := half_pos htpos
  have hhat : t / 2 ≤ t := by linarith
  have hw2_sq (i : TensorEigenIdx g 0 0) : (w i) ^ 2 =
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ σ := by
    dsimp [w]
    rw [rpow_sq_eq (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (σ / 2)]
    congr 1
    ring
  have hd2 : Summable (fun i : TensorEigenIdx g 0 0 => (d i) ^ 2) := by
    change Summable (fun i : TensorEigenIdx g 0 0 =>
      (tensorL2Coeff (I := I) (M := M) hc u₀ i) ^ 2)
    exact tensorL2Coeff_summable_sq (I := I) (M := M) hc u₀
  have hsumB2 : Summable (fun i : TensorEigenIdx g 0 0 => (B i) ^ 2) := by
    have hsum := summable_exp_mul_pow (I := I) (M := M) g htail N₀ hhalf
      (le_rfl : t / 2 ≤ t / 2)
    exact Summable.congr hsum (fun i => by
      dsimp [B]
      calc
        Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * (t / 2))) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ N₀
            = Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t)) *
                (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ σ := by
              congr 1
              · congr 1
                ring
              · dsimp [σ]
                rw [Real.rpow_natCast]
        _ = (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t) / 2) * w i) ^ 2 := by
              rw [mul_pow, exp_sq_eq, hw2_sq i]
              congr 1
              · congr 1
                ring
              )
  obtain ⟨Md, hMd0, hlambdabdd⟩ := exists_pow_mul_exp_neg_mul_bddAbove (t / 2) hhalf 2
  have hlami2 (i : TensorEigenIdx g 0 0) :
      TensorEigenIdx.lambda (I := I) (M := M) i ^ 2 *
          Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t)) ≤ Md := by
    have h := hlambdabdd (TensorEigenIdx.lambda (I := I) (M := M) i)
      (tensor_lambda_nonneg (I := I) (M := M) i)
    calc
      TensorEigenIdx.lambda (I := I) (M := M) i ^ 2 *
          Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t))
          = TensorEigenIdx.lambda (I := I) (M := M) i ^ 2 *
              Real.exp (-(2 * (t / 2) * TensorEigenIdx.lambda (I := I) (M := M) i)) := by
            congr 1
            congr 1
            ring
      _ ≤ Md := h
  have hsumA2 : Summable (fun i : TensorEigenIdx g 0 0 => (A i) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) ?_ (hd2.mul_left Md)
    intro i
    calc
      (A i) ^ 2
          = TensorEigenIdx.lambda (I := I) (M := M) i ^ 2 *
              Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t)) * (d i) ^ 2 := by
            dsimp [A]
            rw [mul_pow, mul_pow, sq_abs]
            rw [exp_sq_eq]
            congr 1
            ring_nf
      _ ≤ Md * (d i) ^ 2 := by
            exact mul_le_mul (hlami2 i) (le_rfl)
              (sq_nonneg _) hMd0
  have hAMGM (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith only [sq_nonneg (a - b)]
  have hc_abs_lambda (i : TensorEigenIdx g 0 0) :
      |TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i t| =
        TensorEigenIdx.lambda (I := I) (M := M) i *
          Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * |d i| := by
    unfold scalarHeatCoeff
    rw [abs_mul, abs_mul]
    rw [abs_of_nonneg (tensor_lambda_nonneg (I := I) (M := M) i)]
    rw [abs_of_nonneg (Real.exp_pos _).le]
    dsimp [d]
    ring
  have hprod (i : TensorEigenIdx g 0 0) :
      |TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i t| * w i = A i * B i := by
    calc
      |TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i t| * w i
          = (TensorEigenIdx.lambda (I := I) (M := M) i *
              Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) * |d i|) * w i := by
            rw [hc_abs_lambda]
      _ = TensorEigenIdx.lambda (I := I) (M := M) i *
            Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t) / 2) * |d i| *
            (Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t) / 2) * w i) := by
            have hsplit : Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) =
                Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t) / 2) *
                  Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i * t) / 2) := by
              rw [← Real.exp_add]
              congr 1
              ring
            rw [hsplit]
            ring
      _ = A i * B i := rfl
  have hsum2 : Summable (fun i : TensorEigenIdx g 0 0 =>
      ((A i) ^ 2 + (B i) ^ 2) / 2) :=
    (hsumA2.add hsumB2).div_const 2
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
      (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (σ / 2)))
    ?_ hsum2
  intro i
  calc
    |TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i t| * w i
        = A i * B i := hprod i
    _ ≤ ((A i) ^ 2 + (B i) ^ 2) / 2 := hAMGM (A i) (B i)
    _ = ((A i) ^ 2 + (B i) ^ 2) / 2 := rfl

theorem scalarHeatFlowTensorTimeDeriv_contMDiffOn
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a) (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (N : ℕ)
      (fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) q.1 q.2)
      (Set.Icc a b ×ˢ Set.univ) := by
  classical
  have hU : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := by
    intro s hs
    exact lt_of_lt_of_le ha (Set.mem_Icc.mp hs).1
  have hc (i : TensorEigenIdx g 0 0) :
      ContDiffOn ℝ (N : ℕ) (fun s : ℝ => -TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i s) (Set.Ioi (0 : ℝ)) := by
    exact (contDiff_const.mul
      (scalarHeatCoeff_contDiff (I := I) (M := M) g u₀ i (N : ℕ∞))).contDiffOn
  have hmass : ∀ j : ℕ, j ≤ N → ∀ m : ℕ,
      ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
        ∀ i t, t ∈ Set.Icc a b →
          tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (fun s : ℝ => -TensorEigenIdx.lambda (I := I) (M := M) i *
              scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2 ≤ Cm i := by
    intro j hj m
    obtain ⟨Cm, hCm, hCm_le⟩ :=
      scalarHeatCoeff_weighted_deriv_sq_le (I := I) (M := M) g u₀ ha (j + 1) m
    refine ⟨Cm, hCm, ?_⟩
    intro i t ht'
    have hder :
        iteratedDeriv j (fun s : ℝ => -TensorEigenIdx.lambda (I := I) (M := M) i *
            scalarHeatCoeff (I := I) (M := M) g u₀ i s) t =
          -TensorEigenIdx.lambda (I := I) (M := M) i *
            iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t := by
      convert (iteratedDeriv_mul_const_field
          (f := fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s)
          (c := -TensorEigenIdx.lambda (I := I) (M := M) i) (n := j) (x := t)) using 1
      · ring_nf
      · ring_nf
    have h1 := scalarHeatCoeff_iteratedDeriv (I := I) (M := M) g u₀ i t j
    have h2 := scalarHeatCoeff_iteratedDeriv (I := I) (M := M) g u₀ i t (j + 1)
    calc
      tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv j (fun s : ℝ => -TensorEigenIdx.lambda (I := I) (M := M) i *
            scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2
          = tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
              (-TensorEigenIdx.lambda (I := I) (M := M) i *
                iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2 := by
            rw [hder]
      _ = tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv (j + 1) (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g u₀ i s) t) ^ 2 := by
            congr 1
            rw [h1, h2]
            rw [pow_succ']
            ring_nf
      _ ≤ Cm i := hCm_le i t ht'
  simpa using (scalar_path_recon (I := I) (M := M) g htail hab N
    (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
      scalarHeatCoeff (I := I) (M := M) g u₀ i s)
    (U := Set.Ioi (0 : ℝ)) (by exact isOpen_Ioi) hU hc hmass)

theorem scalarHeatFlowTensorTimeDeriv_contMDiffOn_top
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) q.1 q.2)
      (Set.Icc a b ×ˢ Set.univ) := by
  rw [contMDiffOn_infty]
  intro n
  exact scalarHeatFlowTensorTimeDeriv_contMDiffOn (I := I) (M := M) g u₀ htail hab ha n

theorem scalarHeatFlowTensorTimeDeriv_slice_contMDiff
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M =>
      scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x) := by
  classical
  let a' : ℝ := a / 2
  let b' : ℝ := b + 1
  have ha' : 0 < a' := by
    dsimp [a']
    positivity
  have hab' : a' < b' := by
    dsimp [a', b']
    linarith
  have ht_int : t ∈ Set.Ioo a' b' := by
    have ht1 : a ≤ t := (Set.mem_Icc.mp ht).1
    have ht2 : t ≤ b := (Set.mem_Icc.mp ht).2
    dsimp [a', b']
    constructor <;> linarith
  have hjoint := scalarHeatFlowTensorTimeDeriv_contMDiffOn_top (I := I) (M := M) g u₀ htail hab' ha'
  have hjoint' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) q.1 q.2)
      (Set.Ioo a' b' ×ˢ Set.univ) :=
    hjoint.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)
  intro x
  have hq : (t, x) ∈ interior (Set.Ioo a' b' ×ˢ Set.univ) := by
    rw [(isOpen_Ioo.prod isOpen_univ).interior_eq]
    exact ⟨ht_int, Set.mem_univ x⟩
  have hat : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) q.1 q.2) (t, x) :=
    hjoint'.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht_int, Set.mem_univ x⟩)
  have hslice_map : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => (t, y)) x := by
    exact ContMDiffAt.prodMk (contMDiffAt_const (c := t) (x := x)) (contMDiffAt_id (x := x))
  exact ContMDiffAt.comp (x := x)
    (f := fun y : M => (t, y))
    (g := fun q : ℝ × M => scalarSpecSum (I := I) (M := M) g
      (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i s) q.1 q.2)
    (hg := hat) (hf := hslice_map)

noncomputable def scalarHeatFlowTimeDerivSliceTensor
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : SmoothScalar g :=
  ⟨fun x => scalarSpecSum (I := I) (M := M) g
      (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
        scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x,
    scalarHeatFlowTensorTimeDeriv_slice_contMDiff (I := I) (M := M) g u₀ htail hab ha ht⟩

theorem scalarHeatCoeff_lambda_eq_inner_slice
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (j : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g j,
        smoothToLp (I := I) (M := M) g
          (scalarHeatFlowTimeDerivSliceTensor g u₀ htail hab ha ht)⟫_ℝ =
      -TensorEigenIdx.lambda (I := I) (M := M) j *
        scalarHeatCoeff (I := I) (M := M) g u₀ j t := by
  classical
  let c : TensorEigenIdx g 0 0 → ℝ := fun i =>
    -(TensorEigenIdx.lambda (I := I) (M := M) i *
      scalarHeatCoeff (I := I) (M := M) g u₀ i t)
  let slice : SmoothScalar g :=
    scalarHeatFlowTimeDerivSliceTensor g u₀ htail hab ha ht
  have hslice (x : M) : slice.toFun x =
      ∑' i : TensorEigenIdx g 0 0, c i * (scalarEigenFunction g i).toFun x := by
    dsimp [slice, c]
    unfold scalarHeatFlowTimeDerivSliceTensor scalarSpecSum
    apply tsum_congr
    intro i
    congr 1
    ring
  have h := scalarSpecCoeff_eq_inner g c slice hslice
    ((summable_abs_scalarHeatCoeff_lambda_mul_hsWeight g u₀ htail ha ht.1).congr
      (fun i => by dsimp [c]; rw [abs_neg])) j
  simpa only [c, neg_mul] using h

theorem heatPower_one_inner_eq_lambda_coeff
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    {t : ℝ} (ht : 0 < t) (j : TensorEigenIdx g 0 0) :
    ⟪scalarEigenFunctionLp g j,
        heatPower (I := I) (M := M) g 1 t (tensor00ScalarL2Equiv g u₀)⟫_ℝ =
      TensorEigenIdx.lambda (I := I) (M := M) j *
        scalarHeatCoeff (I := I) (M := M) g u₀ j t := by
  let b := resolventHilbertEigenbasisSigma g
  let lam := TensorEigenIdx.lambda j
  have hv : heatSemigroup g 1 (scalarEigenFunctionLp g j) =
      Real.exp (-lam) • scalarEigenFunctionLp g j := by
    rw [heatSemigroup_apply_scalarEigenFunctionLp g j zero_le_one, mul_one]
  have he : heatPower g 1 t (scalarEigenFunctionLp g j) =
      (lam ^ 1 * Real.exp (-lam * t)) • scalarEigenFunctionLp g j :=
    b.heatPower_apply_of_heatSemigroup_eigenvector (fun i => EigenIdx.lambda_nonneg i) hv 1 ht
  have hsym : IsSelfAdjoint (heatPower g 1 t) :=
    b.heatPower_isSelfAdjoint (fun i => EigenIdx.lambda_nonneg i) 1 ht
  rw [← hsym.isSymmetric.apply_clm, he, real_inner_smul_left, inner_scalarEigenFunctionLp_equiv,
    pow_one, mul_assoc]
  rfl

theorem scalarHeatFlowTimeDerivSliceTensor_toL2_eq_neg_heatPower
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    smoothToLp (I := I) (M := M) g
        (scalarHeatFlowTimeDerivSliceTensor g u₀ htail hab ha ht) =
      -(heatPower (I := I) (M := M) g 1 t (tensor00ScalarL2Equiv g u₀)) := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le ha (Set.mem_Icc.mp ht).1
  apply ext_scalarEigenFunctionLp g
  intro i
  rw [scalarHeatCoeff_lambda_eq_inner_slice g u₀ htail hab ha ht i, inner_neg_right,
    heatPower_one_inner_eq_lambda_coeff g u₀ ht0 i, neg_mul]

theorem scalarHeatFlowSliceTensor_laplacian_toL2_eq_neg_heatPower
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    smoothToLp (I := I) (M := M) g
        (scalarHeatFlowSliceTensor g u₀ htail hab ha ht).laplacian =
      -(heatPower (I := I) (M := M) g 1 t (tensor00ScalarL2Equiv g u₀)) := by
  classical
  have ht0 : 0 < t := lt_of_lt_of_le ha (Set.mem_Icc.mp ht).1
  let slice : SmoothScalar g := scalarHeatFlowSliceTensor g u₀ htail hab ha ht
  let u_dom : laplacianDomain (I := I) (M := M) g :=
    ⟨smoothToH1Compl (I := I) (M := M) g slice,
      smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) slice⟩
  let heat_dom : laplacianDomain (I := I) (M := M) g :=
    ⟨heatSemigroupExplicitLift (I := I) (M := M) g 0 t (tensor00ScalarL2Equiv g u₀),
      heatSemigroupExplicitLift_zero_mem_laplacianDomain
        (I := I) (M := M) g t (tensor00ScalarL2Equiv g u₀)⟩
  have hu_dom_lp : H1ComplToLp (I := I) (M := M) g (u_dom : H1Compl g) =
      heatSemigroup (I := I) (M := M) g t (tensor00ScalarL2Equiv g u₀) := by
    change H1ComplToLp (I := I) (M := M) g
        (smoothToH1Compl (I := I) (M := M) g slice) = _
    rw [H1ComplToLp_smoothToH1Compl]
    exact scalarHeatFlowSliceTensor_toL2_eq_heatSemigroup
      (I := I) (M := M) g u₀ htail hab ha ht
  have hheat_dom_lp : H1ComplToLp (I := I) (M := M) g (heat_dom : H1Compl g) =
      heatSemigroup (I := I) (M := M) g t (tensor00ScalarL2Equiv g u₀) := by
    exact H1ComplToLp_heatSemigroupExplicitLift
      (I := I) (M := M) g 0 ht0 (tensor00ScalarL2Equiv g u₀)
  have hdom : u_dom = heat_dom := by
    apply Subtype.ext
    exact H1ComplToLp_injective (I := I) (M := M) g
      (hu_dom_lp.trans hheat_dom_lp.symm)
  have hu_laplacian : laplacianOp (I := I) (M := M) g u_dom =
      -(heatPower (I := I) (M := M) g 1 t (tensor00ScalarL2Equiv g u₀)) := by
    rw [hdom]
    exact laplacianOp_heatSemigroupExplicitLift_zero_eq_neg_heatPower_one
      (I := I) (M := M) g ht0 (tensor00ScalarL2Equiv g u₀)
  rw [← laplacianOp_smoothToH1Compl_eq_smoothToLp_laplacian (I := I) (M := M) slice]
  exact hu_laplacian

theorem scalarHeatFlowTensor_laplacian_eq_time_deriv
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (x : M) :
    laplacian (I := I) (LeviCivita (I := I) g) g (fun x => scalarHeatFlowTensor g u₀ t x) x =
      scalarSpecSum (I := I) (M := M) g
        (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
          scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x := by
  classical
  let slice : SmoothScalar g := scalarHeatFlowSliceTensor g u₀ htail hab ha ht
  let dslice : SmoothScalar g := scalarHeatFlowTimeDerivSliceTensor g u₀ htail hab ha ht
  have hlp : smoothToLp (I := I) (M := M) g slice.laplacian =
      -(heatPower (I := I) (M := M) g 1 t (tensor00ScalarL2Equiv g u₀)) :=
    scalarHeatFlowSliceTensor_laplacian_toL2_eq_neg_heatPower
      (I := I) (M := M) g u₀ htail hab ha ht
  have hd : smoothToLp (I := I) (M := M) g dslice =
      -(heatPower (I := I) (M := M) g 1 t (tensor00ScalarL2Equiv g u₀)) :=
    scalarHeatFlowTimeDerivSliceTensor_toL2_eq_neg_heatPower
      (I := I) (M := M) g u₀ htail hab ha ht
  have hle : slice.laplacian = dslice :=
    smoothToLp_injective (I := I) (M := M) g (hlp.trans hd.symm)
  have hx : (slice.laplacian).toFun x = dslice.toFun x :=
    congrFun (congrArg SmoothScalar.toFun hle) x
  calc
    laplacian (I := I) (LeviCivita (I := I) g) g (fun x => scalarHeatFlowTensor g u₀ t x) x
        = (slice.laplacian).toFun x := by
          change laplacian (I := I) (LeviCivita (I := I) g) g slice.toFun x =
            (slice.laplacian).toFun x
          rw [laplacian_levi_eq (I := I) g
            slice.smooth x]
          rw [← SmoothScalar.laplacian_toFun]
    _ = dslice.toFun x := hx
    _ = scalarSpecSum (I := I) (M := M) g
          (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
            scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x := rfl

theorem scalarHeatFlowTensor_isHeatOnStationary
    (g : SmoothRiemannianMetric I M) (u₀ : TensorL2 0 0 g)
    (htail : EigenvalueTailSummable g 0 0)
    {a b : ℝ} (hab : a < b) (ha : 0 < a) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed a b hab.le) g (scalarHeatFlowTensor g u₀) := by
  change DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
    (RealTimeInterval.closed a b hab.le)
    (stationaryMetricFamily g) (fun _ _ => (0 : ℝ)) (scalarHeatFlowTensor g u₀)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (scalarHeatFlowTensor_contMDiffOn_top (I := I) (M := M) g u₀ htail hab ha).mono
      (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)
  · exact (scalarHeatFlowTensor_contMDiffOn_top (I := I) (M := M) g u₀ htail hab ha).continuousOn
  · intro t ht
    exact scalarHeatFlowTensor_slice_contMDiff (I := I) (M := M) g u₀ htail hab ha ht
  · intro t ht x
    have htIcc : t ∈ Set.Icc a b :=
      Set.mem_Icc.mpr ⟨(Set.mem_Ioo.mp ht).1.le, (Set.mem_Ioo.mp ht).2.le⟩
    have hderiv := scalarHeatFlowTensor_hasDerivAt (I := I) (M := M) g u₀ htail hab ha ht x
    have hlap := scalarHeatFlowTensor_laplacian_eq_time_deriv
      (I := I) (M := M) g u₀ htail hab ha htIcc x
    refine hderiv.congr_deriv ?_
    calc
      scalarSpecSum (I := I) (M := M) g
          (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
            scalarHeatCoeff (I := I) (M := M) g u₀ i s) t x
          = laplacian (I := I) (LeviCivita (I := I) g) g
              (fun x => scalarHeatFlowTensor g u₀ t x) x := hlap.symm
      _ = laplacianAt (I := I) (stationaryMetricFamily g) t (scalarHeatFlowTensor g u₀ t) x +
            0 * scalarHeatFlowTensor g u₀ t x := by
            unfold laplacianAt stationaryMetricFamily
            simp [zero_mul, add_zero]
            rfl

theorem scalarHeatFlow_isHeatOnStationary
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {a b : ℝ} (hab : a < b) (ha : 0 < a) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed a b hab.le) g (scalarHeatFlow g u₀) := by
  have h := scalarHeatFlowTensor_isHeatOnStationary (I := I) (M := M) g
    ((tensor00ScalarL2Equiv g).symm u₀) (scalar_eigen_tail (I := I) (M := M) g) hab ha
  simpa [scalarHeatFlow] using h

theorem scalarHeatFlowSlice_toL2_eq_heatSemigroup
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    smoothToLp (I := I) (M := M) g (scalarHeatFlowSlice g u₀ hab ha ht) =
      heatSemigroup (I := I) (M := M) g t u₀ := by
  have h := scalarHeatFlowSliceTensor_toL2_eq_heatSemigroup (I := I) (M := M) g
    ((tensor00ScalarL2Equiv g).symm u₀) (scalar_eigen_tail (I := I) (M := M) g) hab ha ht
  simpa [scalarHeatFlowSlice] using h

theorem scalarHeatFlow_slice_contMDiff
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {a b : ℝ} (hab : a < b) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => scalarHeatFlow g u₀ t x) := by
  have h := scalarHeatFlowTensor_slice_contMDiff (I := I) (M := M) g
    ((tensor00ScalarL2Equiv g).symm u₀) (scalar_eigen_tail (I := I) (M := M) g) hab ha ht
  simpa [scalarHeatFlow] using h

theorem scalarHeatFlowTensor_zero_apply
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g) (x : M) :
    scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) 0 x = u₀.toFun x := by
  unfold scalarHeatFlowTensor
  refine scalarSpecSum_eq_of_smooth g _ u₀ 0 ?_ x
  intro i
  rw [inner_scalarEigenFunctionLp_smooth]
  simp [scalarHeatCoeff]

private lemma summable_abs_tensorL2Coeff_mul_hsWeight_of_smooth
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0) :
    Summable (fun i : TensorEigenIdx g 0 0 =>
      |tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
        (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i| *
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
          (((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) / 2)) := by
  classical
  let N₀ : ℕ := Module.finrank ℝ E / 2 + 1
  let σ : ℝ := (N₀ : ℝ)
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0
  let d : TensorEigenIdx g 0 0 → ℝ := fun i =>
    tensorL2Coeff (I := I) (M := M) hc (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i
  obtain ⟨p, hp, htail_p⟩ := htail
  have htail_p2 : Summable (fun i : TensorEigenIdx g 0 0 =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p)) := htail_p
  have hsmooth : Summable (fun i : TensorEigenIdx g 0 0 =>
      tensorSobolevWeight (I := I) (M := M) i (σ + p) * (d i) ^ 2) := by
    let S : SmoothCcTensor g 0 0 := scalarCcLift g u₀
    let V : TensorHs (I := I) (M := M) g 0 0 (σ + p) :=
      ccTensorToHs (I := I) (M := M) g 0 (σ + p) S
    have hcoeff (i : TensorEigenIdx g 0 0) : (V.coeff i) = d i := by
      dsimp [V, S, d]
    exact Summable.congr V.weighted_summable (fun i => by
      rw [hcoeff i])
  have hAMGM (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith only [sq_nonneg (a - b)]
  have hmain (i : TensorEigenIdx g 0 0) :
      |d i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2) ≤
        (tensorSobolevWeight (I := I) (M := M) i (σ + p) * (d i) ^ 2 +
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p)) / 2 := by
    let x : ℝ := 1 + TensorEigenIdx.lambda (I := I) (M := M) i
    have hx0 : 0 < x := by
      dsimp [x]
      linarith [tensor_lambda_nonneg (I := I) (M := M) i]
    calc
      |d i| * x ^ (σ / 2)
          = (|d i| * x ^ ((σ + p) / 2)) * x ^ (-(p / 2)) := by
            rw [mul_assoc]
            congr 1
            rw [← Real.rpow_add hx0 ((σ + p) / 2) (-(p / 2))]
            congr 1
            ring_nf
      _ ≤ ((|d i| * x ^ ((σ + p) / 2)) ^ 2 + (x ^ (-(p / 2))) ^ 2) / 2 :=
            hAMGM (|d i| * x ^ ((σ + p) / 2)) (x ^ (-(p / 2)))
      _ = (x ^ (σ + p) * (d i) ^ 2 + x ^ (-p)) / 2 := by
            congr 1
            rw [mul_pow, sq_abs]
            rw [rpow_sq_eq hx0.le ((σ + p) / 2)]
            rw [rpow_sq_eq hx0.le (-(p / 2))]
            congr 1
            · ring_nf
            · ring_nf
  have hb : Summable (fun i : TensorEigenIdx g 0 0 =>
      (tensorSobolevWeight (I := I) (M := M) i (σ + p) * (d i) ^ 2 +
        (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p)) / 2) :=
    (hsmooth.add htail_p2).div_const 2
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
      (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (σ / 2)))
    hmain hb

theorem scalarHeatFlowTensor_smoothInitial_continuousOn_closed
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0) {T : ℝ} :
    ContinuousOn (fun q : ℝ × M =>
        scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) q.1 q.2)
      (Set.Icc 0 T ×ˢ (Set.univ : Set M)) := by
  classical
  let N₀ : ℕ := Module.finrank ℝ E / 2 + 1
  let σ : ℝ := (N₀ : ℝ)
  set hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0
  let d : TensorEigenIdx g 0 0 → ℝ := fun i =>
    tensorL2Coeff (I := I) (M := M) hc (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i
  obtain ⟨C0, hC0, hφbdd⟩ := scalarEigenFunction_abs_le (I := I) (M := M) g
  let u : TensorEigenIdx g 0 0 → ℝ := fun i =>
    C0 * (|d i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2))
  have hu_sum : Summable u := by
    have hsum := summable_abs_tensorL2Coeff_mul_hsWeight_of_smooth
      (I := I) (M := M) g u₀ htail
    exact Summable.mul_left C0 (by
      change Summable (fun i : TensorEigenIdx g 0 0 =>
        |d i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2))
      exact hsum)
  let f : TensorEigenIdx g 0 0 → ℝ × M → ℝ := fun i q =>
    Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * q.1) *
      d i * (scalarEigenFunction g i).toFun q.2
  have hf_cont (i : TensorEigenIdx g 0 0) :
      ContinuousOn (f i) (Set.Icc 0 T ×ˢ Set.univ) := by
    dsimp [f]
    exact ((((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        continuous_const).mul
        ((scalarEigenFunction g i).smooth.continuous.comp continuous_snd))).continuousOn
  have hfu (i : TensorEigenIdx g 0 0) (q : ℝ × M) (hq : q ∈ Set.Icc 0 T ×ˢ Set.univ) :
      ‖f i q‖ ≤ u i := by
    dsimp [f, u]
    have ht0 : 0 ≤ q.1 := (Set.mem_Icc.mp hq.1).1
    have hlam0 : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
      tensor_lambda_nonneg (I := I) (M := M) i
    let e : ℝ := Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * q.1)
    let phi : ℝ := (scalarEigenFunction g i).toFun q.2
    have he_le : e ≤ 1 := by
      dsimp [e]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hφ : |(scalarEigenFunction g i).toFun q.2| ≤
        C0 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2) :=
      hφbdd i q.2
    have he1 : |e| ≤ 1 := by
      rw [abs_of_nonneg (Real.exp_pos _).le]
      exact he_le
    have hd0 : 0 ≤ |d i| := abs_nonneg _
    calc
      ‖e * d i * phi‖
          = |e| * |d i| * |phi| := by
            rw [Real.norm_eq_abs]
            rw [abs_mul, abs_mul]
      _ ≤ C0 * (|d i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2)) := by
            calc
              |e| * |d i| * |phi|
                  ≤ 1 * |d i| * |phi| := mul_le_mul
                    (mul_le_mul he1 (le_rfl) (abs_nonneg _) (by positivity))
                    (le_rfl) (abs_nonneg _) (by positivity)
              _ = |d i| * |phi| := by ring
              _ ≤ |d i| * (C0 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2)) :=
                    mul_le_mul_of_nonneg_left hφ hd0
              _ = C0 * (|d i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2)) := by ring
  have hcont := continuousOn_tsum (f := f) (s := Set.Icc 0 T ×ˢ Set.univ) hf_cont hu_sum hfu
  refine hcont.congr ?_
  intro q hq
  dsimp [f]
  unfold scalarHeatFlowTensor scalarSpecSum
  apply tsum_congr
  intro i
  unfold scalarHeatCoeff
  dsimp [d]
  rfl

theorem scalarHeatFlowTensorSmoothInitial_slice_contMDiff
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M =>
      scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    have hf : (fun x : M =>
        scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) 0 x) =
        u₀.toFun := by
      funext x
      exact scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x
    rw [hf]
    exact u₀.smooth
  · have htpos : 0 < t := lt_of_le_of_ne (Set.mem_Icc.mp ht).1 (Ne.symm ht0)
    have hε : 0 < t / 2 := half_pos htpos
    have hεT : t / 2 < T := lt_of_lt_of_le (half_lt_self htpos) (Set.mem_Icc.mp ht).2
    have ht' : t ∈ Set.Icc (t / 2) T :=
      Set.mem_Icc.mpr ⟨(half_lt_self htpos).le, (Set.mem_Icc.mp ht).2⟩
    exact scalarHeatFlowTensor_slice_contMDiff (I := I) (M := M) g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) htail hεT hε ht'

noncomputable def scalarHeatFlowTensorSmoothInitialSlice
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) : SmoothScalar g :=
  ⟨fun x => scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x,
    scalarHeatFlowTensorSmoothInitial_slice_contMDiff (I := I) (M := M) g u₀ htail ht⟩

theorem scalarHeatFlowTensor_isHeatOnStationary_smoothInitial
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} (hT : 0 ≤ T) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed 0 T hT) g
      (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀))) := by
  change DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
    (RealTimeInterval.closed 0 T hT)
    (stationaryMetricFamily g) (fun _ _ => (0 : ℝ))
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have htpos : 0 < t := (Set.mem_Ioo.mp ht).1
    have htT : t < T := (Set.mem_Ioo.mp ht).2
    let ε : ℝ := t / 2
    have hε0 : 0 < ε := by
      dsimp [ε]
      positivity
    have hεt : ε < t := by
      dsimp [ε]
      exact half_lt_self htpos
    have hεT : ε < T := lt_of_lt_of_le hεt htT.le
    refine ⟨Set.Ioo ε T ×ˢ (Set.univ : Set M), isOpen_Ioo.prod isOpen_univ,
      ⟨⟨hεt, htT⟩, Set.mem_univ x⟩, ?_⟩
    have hjoint := scalarHeatFlowTensor_contMDiffOn_top (I := I) (M := M) g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) htail hεT hε0
    have hsub : Set.Ioo ε T ⊆ Set.Ioo 0 T := by
      intro s hs
      exact ⟨lt_trans hε0 (Set.mem_Ioo.mp hs).1, (Set.mem_Ioo.mp hs).2⟩
    have hinter : (Set.Ioo 0 T ×ˢ (Set.univ : Set M)) ∩
        (Set.Ioo ε T ×ˢ (Set.univ : Set M)) =
        Set.Ioo ε T ×ˢ (Set.univ : Set M) := by
      rw [Set.prod_inter_prod (s₁ := Set.Ioo 0 T) (t₁ := (Set.univ : Set M))
        (s₂ := Set.Ioo ε T) (t₂ := (Set.univ : Set M))]
      congr 1
      · rw [inter_comm]
        exact (Set.inter_eq_left.mpr hsub)
      · simp
    change ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q => scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) q.1 q.2)
      ((Set.Ioo 0 T ×ˢ (Set.univ : Set M)) ∩ (Set.Ioo ε T ×ˢ (Set.univ : Set M)))
    rw [hinter]
    exact hjoint.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Subset.rfl)
  · exact scalarHeatFlowTensor_smoothInitial_continuousOn_closed (I := I) (M := M) g u₀ htail
  · intro t ht
    exact scalarHeatFlowTensorSmoothInitial_slice_contMDiff (I := I) (M := M) g u₀ htail ht
  · intro t ht x
    have htpos : 0 < t := (Set.mem_Ioo.mp ht).1
    have htT : t < T := (Set.mem_Ioo.mp ht).2
    have hε : 0 < t / 2 := half_pos htpos
    have hεT : t / 2 < T := lt_of_lt_of_le (half_lt_self htpos) htT.le
    have hderiv := scalarHeatFlowTensor_hasDerivAt (I := I) (M := M) g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) htail hεT hε
      (Set.mem_Ioo.mpr ⟨half_lt_self htpos, htT⟩) x
    have hlap := scalarHeatFlowTensor_laplacian_eq_time_deriv (I := I) (M := M) g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) htail hεT hε
      (Set.mem_Icc.mpr ⟨(half_lt_self htpos).le, htT.le⟩) x
    refine hderiv.congr_deriv ?_
    calc
      scalarSpecSum (I := I) (M := M) g
          (fun i s => -TensorEigenIdx.lambda (I := I) (M := M) i *
            scalarHeatCoeff (I := I) (M := M) g
              (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s) t x
          = laplacian (I := I) (LeviCivita (I := I) g) g
              (fun x => scalarHeatFlowTensor g
                (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x) x := hlap.symm
      _ = laplacianAt (I := I) (stationaryMetricFamily g) t
            (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t) x +
            0 * scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x := by
            unfold laplacianAt stationaryMetricFamily
            simp [zero_mul, add_zero]
            rfl

theorem scalarHeatFlowTensorSmoothInitialSlice_toL2_eq_heatSemigroup
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    smoothToLp (I := I) (M := M) g
        (scalarHeatFlowTensorSmoothInitialSlice g u₀ htail ht) =
      heatSemigroup (I := I) (M := M) g t (smoothToLp (I := I) (M := M) g u₀) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    rw [show heatSemigroup (I := I) (M := M) g 0 (smoothToLp (I := I) (M := M) g u₀) =
        smoothToLp (I := I) (M := M) g u₀ by simp]
    exact congrArg (smoothToLp (I := I) (M := M) g) (by
      apply SmoothScalar.ext
      funext x
      dsimp [scalarHeatFlowTensorSmoothInitialSlice]
      exact scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x)
  · have htpos : 0 < t := lt_of_le_of_ne (Set.mem_Icc.mp ht).1 (Ne.symm ht0)
    have hε : 0 < t / 2 := half_pos htpos
    have hεT : t / 2 < T := lt_of_lt_of_le (half_lt_self htpos) (Set.mem_Icc.mp ht).2
    have ht' : t ∈ Set.Icc (t / 2) T :=
      Set.mem_Icc.mpr ⟨(half_lt_self htpos).le, (Set.mem_Icc.mp ht).2⟩
    have hslice := scalarHeatFlowSliceTensor_toL2_eq_heatSemigroup (I := I) (M := M) g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) htail hεT hε ht'
    have hU := tensor00ScalarL2Equiv_scalarCcLift g u₀
    have hsame : scalarHeatFlowTensorSmoothInitialSlice g u₀ htail ht =
        scalarHeatFlowSliceTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) htail hεT hε ht' := by
      apply SmoothScalar.ext
      rfl
    rw [hsame, ← hU]
    exact hslice

private theorem scalarHeatFlowTensorSmoothInitial_restrict_eq
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} {ε : ℝ} (hε0 : 0 < ε) (hεT : ε < T)
    {t : ℝ} (ht : t ∈ Set.Icc ε T) :
    scalarHeatFlowTensorSmoothInitialSlice g u₀ htail
        (Set.mem_Icc.mpr ⟨le_trans hε0.le (Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2⟩) =
      scalarHeatFlowSliceTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) htail hεT hε0 ht := by
  apply SmoothScalar.ext
  rfl

theorem scalarHeatFlowTensor_smoothInitial_unique
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} (hT : 0 ≤ T)
    (v : ℝ → M → ℝ)
    (hv : DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed 0 T hT) g v)
    (hinit : ∀ x : M, v 0 x = u₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      v t x = scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x := by
  classical
  have hu : DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed 0 T hT) g
      (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀))) :=
    scalarHeatFlowTensor_isHeatOnStationary_smoothInitial (I := I) (M := M) g u₀ htail hT
  have hinit' : ∀ x : M,
      scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) 0 x = v 0 x := by
    intro x
    rw [scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x]
    exact (hinit x).symm
  have hle := DifferentialGeometry.Analysis.Parabolic.heat_eq_of_initial_eq
    (I := I) (stationaryMetricFamily g) hT
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀))) v hu hv hinit'
  intro t ht x
  exact (hle t ht x).symm

theorem scalarHeatFlowTensor_smoothInitial_comparison
    (g : SmoothRiemannianMetric I M) (u₀ v₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} (hT : 0 ≤ T)
    (hinit : ∀ x : M, u₀.toFun x ≤ v₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x ≤
        scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g v₀)) t x := by
  classical
  have hu := scalarHeatFlowTensor_isHeatOnStationary_smoothInitial
    (I := I) (M := M) g u₀ htail hT
  have hv := scalarHeatFlowTensor_isHeatOnStationary_smoothInitial
    (I := I) (M := M) g v₀ htail hT
  have hinit' : ∀ x : M,
      scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) 0 x ≤
        scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g v₀)) 0 x := by
    intro x
    rw [scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x,
      scalarHeatFlowTensor_zero_apply (I := I) (M := M) g v₀ x]
    exact hinit x
  exact DifferentialGeometry.Analysis.Parabolic.heat_comparison
    (I := I) (stationaryMetricFamily g) hT
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)))
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g v₀))) hu hv hinit'

theorem scalarHeatFlowTensor_smoothInitial_nonneg
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} (hT : 0 ≤ T)
    (hinit : ∀ x : M, 0 ≤ u₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      0 ≤ scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x := by
  classical
  have hzero : DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed 0 T hT) g (fun _ _ => (0 : ℝ)) := by
    change DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 T hT) (stationaryMetricFamily g)
      (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact contMDiffOn_const
    · exact continuousOn_const
    · intro t ht
      exact contMDiff_const
    · intro t ht x
      have hd : HasDerivAt (fun s : ℝ => (0 : ℝ)) (0 : ℝ) t :=
        hasDerivAt_const (c := (0 : ℝ)) (x := t)
      refine hd.congr_deriv ?_
      have hgrad (y : M) : gradientFun (I := I) g (fun _ : M => (0 : ℝ)) y = 0 := by
        apply gradientFun_eq_zero_of_mfderiv_eq_zero
        simp
      have hgrad_fun : gradientFun (I := I) g (fun _ : M => (0 : ℝ)) =
          fun y : M => (0 : TangentSpace I y) := by
        funext y
        exact hgrad y
      have hlap : laplacianAt (I := I) (stationaryMetricFamily g) t
          (fun _ : M => (0 : ℝ)) x = 0 := by
        unfold laplacianAt stationaryMetricFamily
        exact laplacian_const (I := I) (LeviCivita (I := I) g) g (0 : ℝ) x
      rw [hlap]
      simp
  exact DifferentialGeometry.Analysis.Parabolic.heat_comparison
    (I := I) (stationaryMetricFamily g) hT (fun _ _ => (0 : ℝ))
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)))
    hzero (scalarHeatFlowTensor_isHeatOnStationary_smoothInitial (I := I) (M := M) g u₀ htail hT)
    (fun x => by
      rw [scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x]
      exact hinit x)

theorem scalarHeatFlowTensor_smoothInitial_mass_invariant
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x, scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, u₀.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  let slice : SmoothScalar g := scalarHeatFlowTensorSmoothInitialSlice g u₀ htail ht
  have hslice := scalarHeatFlowTensorSmoothInitialSlice_toL2_eq_heatSemigroup
    (I := I) (M := M) g u₀ htail ht
  have hmass := heatSemigroup_mass_invariant (I := I) (M := M) g
    (smoothToLp (I := I) (M := M) g u₀) (Set.mem_Icc.mp ht).1
  calc
    (∫ x, scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g))
        = ∫ x, (smoothToLp (I := I) (M := M) g slice : M → ℝ) x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
          apply MeasureTheory.integral_congr_ae
          have hae := MemLp.coeFn_toLp (f := slice.toFun) (p := (2 : ℝ≥0∞))
            (μ := riemannianVolumeMeasure (I := I) (M := M) g) slice.memLp_two
          filter_upwards [hae] with x hx
          dsimp [slice, scalarHeatFlowTensorSmoothInitialSlice]
          exact hx.symm
    _ = ∫ x, (heatSemigroup (I := I) (M := M) g t (smoothToLp (I := I) (M := M) g u₀) :
            M → ℝ) x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
          apply MeasureTheory.integral_congr_ae
          have hae : (smoothToLp (I := I) (M := M) g slice : M → ℝ) =ᵐ[
              riemannianVolumeMeasure (I := I) (M := M) g]
              (heatSemigroup (I := I) (M := M) g t (smoothToLp (I := I) (M := M) g u₀) :
                M → ℝ) := by
            rw [← hslice]
          filter_upwards [hae] with x hx
          exact hx
    _ = ∫ x, (smoothToLp (I := I) (M := M) g u₀ : M → ℝ) x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := hmass
    _ = ∫ x, u₀.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [MemLp.coeFn_toLp (f := u₀.toFun) (p := (2 : ℝ≥0∞))
            (μ := riemannianVolumeMeasure (I := I) (M := M) g) u₀.memLp_two] with x hx
          exact hx

noncomputable def scalarForcingCoeff
    (g : SmoothRiemannianMetric I M)
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (i : TensorEigenIdx g 0 0) (t : ℝ) : ℝ :=
  ⟪scalarEigenFunctionLp g i, f t⟫_ℝ

private lemma scalarForcingCoeff_eq_tensorL2Coeff_of_smoothRep
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (F : ℝ → SmoothScalar g) {U : Set ℝ}
    (hfF : ∀ t : ℝ, t ∈ U → smoothToLp (I := I) (M := M) g (F t) = f t)
    (i : TensorEigenIdx g 0 0) {t : ℝ} (ht : t ∈ U) :
    scalarForcingCoeff (I := I) (M := M) g f i t =
      tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
        (SmoothCcTensor.toL2 (scalarCcLift g (F t))) i := by
  rw [scalarForcingCoeff, ← hfF t ht, inner_scalarEigenFunctionLp_smooth]

noncomputable def scalarForcedCoeff
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (i : TensorEigenIdx g 0 0) (t : ℝ) : ℝ :=
  ⟪scalarEigenFunctionLp g i, mildSolution (I := I) (M := M) g u₀ f t⟫_ℝ

noncomputable def scalarForcedFlow
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (t : ℝ) (x : M) : ℝ :=
  scalarSpecSum (I := I) (M := M) g
    (fun i s => scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t x

theorem scalarForcedCoeff_eq_exp_integral
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hf : ContinuousOn f U) {t : ℝ} (ht : 0 ≤ t)
    (hU0t : Set.Icc (0 : ℝ) t ⊆ U) (i : TensorEigenIdx g 0 0) :
    scalarForcedCoeff (I := I) (M := M) g u₀ f i t =
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        ⟪scalarEigenFunctionLp g i, u₀⟫_ℝ +
      Real.exp (-(TensorEigenIdx.lambda (I := I) (M := M) i) * t) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (TensorEigenIdx.lambda (I := I) (M := M) i * s) *
            scalarForcingCoeff (I := I) (M := M) g f i s := by
  have h := (scalarEigenFunctionLp_eigenfunctional g i).apply_duhamel_factor
    u₀ ht (hf.mono hU0t)
  rw [mul_add] at h
  exact h

theorem scalarForcedCoeff_hasDerivAt
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    {t : ℝ} (ht : 0 < t) (hU0t : Set.Icc (0 : ℝ) t ⊆ U)
    (i : TensorEigenIdx g 0 0) :
    HasDerivAt (fun s : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i s)
      (-(TensorEigenIdx.lambda (I := I) (M := M) i) *
        scalarForcedCoeff (I := I) (M := M) g u₀ f i t +
        scalarForcingCoeff (I := I) (M := M) g f i t) t := by
  exact (scalarEigenFunctionLp_eigenfunctional g i).hasDerivAt_apply_duhamel
    u₀ hU hf ⟨ht, hU0t⟩

theorem scalarForcingCoeff_contDiff
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {N : ℕ∞} (hf : ContDiff ℝ N f) (i : TensorEigenIdx g 0 0) :
    ContDiff ℝ N (fun t : ℝ => scalarForcingCoeff (I := I) (M := M) g f i t) := by
  dsimp [scalarForcingCoeff]
  exact (innerSL (𝕜 := ℝ)
    (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (scalarEigenFunctionLp g i)).contDiff.comp hf

section jointSmoothness

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [CompactSpace M] in
private lemma fiberNormSq_jointContinuousOn
    (g : SmoothRiemannianMetric I M) (r sIdx : ℕ)
    (Ψ : ℝ → SmoothCcTensor g r sIdx) (S : Set ℝ)
    {a b : ℝ} (hSI : Set.Icc a b ⊆ S)
    (hjoint : JointlySmoothCcTensorFamily g r sIdx S Ψ) :
    ContinuousOn (fun p : ℝ × M =>
      riemannianFiberNormSq (I := I) (M := M) g r sIdx p.2 ((Ψ p.1).toSection p.2))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
  have hIccprod : (Set.Icc a b ×ˢ (Set.univ : Set M)) ⊆
      (fun p : ℝ × M => (p.2, p.1)) ⁻¹' ((Set.univ : Set M) ×ˢ S) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact ⟨Set.mem_univ _, hSI ht⟩
  have hswapCont : Continuous (fun p : ℝ × M => (p.2, p.1)) := by fun_prop
  have hv : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' (TensorRSModel r sIdx ℝ E)
        (E := fun z : M => TensorRSSpace r sIdx I z) p.2 ((Ψ p.1).toSection p.2))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
    refine (hjoint.continuousOn.comp hswapCont.continuousOn hIccprod).congr ?_
    rintro ⟨t, x⟩ -
    rfl
  have hψ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk'
        (TensorRSModel r sIdx ℝ E →L[ℝ] TensorRSModel r sIdx ℝ E →L[ℝ] ℝ)
        (E := fun x : M => TensorRSSpace r sIdx I x →L[ℝ] TensorRSSpace r sIdx I x →L[ℝ] ℝ)
        p.2
        (tensorRSRiemannianInnerCLM (I := I) (M := M) g r sIdx p.2))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) :=
    ((tensorRSRiemannianInnerCLM_continuous (I := I) (M := M) g r sIdx).comp continuous_snd).continuousOn
  have happ : ContinuousOn
      (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
        (tensorRSRiemannianInnerCLM (I := I) (M := M) g r sIdx p.2
          ((Ψ p.1).toSection p.2) ((Ψ p.1).toSection p.2)))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) :=
    ContinuousOn.clm_bundle_apply₂ (F₁ := TensorRSModel r sIdx ℝ E)
      (F₂ := TensorRSModel r sIdx ℝ E) (F₃ := ℝ) (b := fun p : ℝ × M => p.2) hψ hv hv
  have hscalar : ContinuousOn
      (fun p : ℝ × M =>
        tensorRSRiemannianInnerCLM (I := I) (M := M) g r sIdx p.2
          ((Ψ p.1).toSection p.2) ((Ψ p.1).toSection p.2))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
    intro p hp
    have hp2 := ((FiberBundle.continuousWithinAt_totalSpace ℝ
      (fun p : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p.2
        (tensorRSRiemannianInnerCLM (I := I) (M := M) g r sIdx p.2
          ((Ψ p.1).toSection p.2) ((Ψ p.1).toSection p.2)))).mp (happ p hp)).2
    exact hp2
  refine hscalar.congr ?_
  rintro ⟨t, x⟩ -
  simp only
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) g r sIdx x
      ((Ψ t).toSection x),
    tensorRSRiemannianInnerCLM_apply]

private noncomputable def scalarTensor0 (b : M) (c : ℝ) : Tensor0SSpace 0 I b :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 b).symm
    (ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => TangentSpace I b) c)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma trivializationAt_tensor0SBundle_zero_fibre_smulRight
    (α b : M) (c : ℝ)
    (hb : b ∈ (trivializationAt (Tensor0SModel 0 ℝ E)
      (fun x : M => Tensor0SSpace 0 I x) α).baseSet) :
    (trivializationAt (TensorRSModel 0 0 ℝ E)
      (fun y : M => TensorRSSpace 0 0 I y) α
      ⟨b, (tensor0SSpaceEvalScalar b).smulRight (scalarTensor0 (I := I) b c)⟩).2 =
      c • (ContinuousLinearMap.id ℝ (Tensor0SModel 0 ℝ E) :
        Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel 0 ℝ E) := by
  set e₀ : Trivialization (Tensor0SModel 0 ℝ E)
      (π (Tensor0SModel 0 ℝ E) (fun x : M => Tensor0SSpace 0 I x)) :=
    trivializationAt (Tensor0SModel 0 ℝ E) (fun x : M => Tensor0SSpace 0 I x) α
  set T : TensorRSSpace 0 0 I b :=
    (tensor0SSpaceEvalScalar b).smulRight (scalarTensor0 (I := I) b c)
  have htriv : (trivializationAt (TensorRSModel 0 0 ℝ E)
      (fun y : M => TensorRSSpace 0 0 I y) α ⟨b, T⟩).2 =
      (e₀.continuousLinearMapAt ℝ b).comp (T.comp (e₀.symmL ℝ b)) := by
    dsimp [e₀, T]
    rfl
  rw [htriv]
  apply ContinuousLinearMap.ext
  intro z
  change e₀.continuousLinearMapAt ℝ b
      (((tensor0SSpaceEvalScalar b).smulRight
        (scalarTensor0 (I := I) b c)).toFun (e₀.symmL ℝ b z)) =
    c • z
  change e₀.continuousLinearMapAt ℝ b
      (((tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) b) (e₀.symmL ℝ b z)) •
        scalarTensor0 (I := I) b c) =
    c • z
  have hlmc : e₀.continuousLinearMapAt ℝ b
        (scalarTensor0 (I := I) b c) =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) c := by
    rw [Trivialization.continuousLinearMapAt_apply]
    rw [Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e₀) hb]
    dsimp
    rw [TensorMultilinear.trivializationAt_tensor0SBundle_zero_fibre
      (fun _ : M => scalarTensor0 (I := I) b c) α b]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
        ((scalarTensor0 (I := I) b c) 0) = _
    congr 1
  have hscalar : (tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) b)
      (e₀.symmL ℝ b z) = z Fin.elim0 := by
    have hA (A : Tensor0SSpace 0 I b) :
        (e₀.continuousLinearMapAt ℝ b A) Fin.elim0 = A Fin.elim0 := by
      rw [Trivialization.continuousLinearMapAt_apply]
      rw [Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e₀) hb]
      dsimp
      rw [TensorMultilinear.trivializationAt_tensor0SBundle_zero_fibre
        (fun _ : M => A) α b]
      rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
      congr 1
      exact Subsingleton.elim _ _
    calc
      (tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) b) (e₀.symmL ℝ b z)
          = (e₀.symmL ℝ b z) Fin.elim0 := by
            rw [Tensor0SSpace.evalScalar_apply]
      _ = (e₀.continuousLinearMapAt ℝ b (e₀.symmL ℝ b z)) Fin.elim0 := by
            rw [← hA (e₀.symmL ℝ b z)]
      _ = z Fin.elim0 := by
            congr 1
            exact Trivialization.continuousLinearMapAt_symmL (e := e₀) hb z
  have hsmul : (z Fin.elim0) •
        ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) c =
      c • z := by
    apply ContinuousMultilinearMap.ext
    intro v
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    subst hv
    simp [smul_apply, ContinuousMultilinearMap.constOfIsEmpty_apply]
    ring
  calc
    e₀.continuousLinearMapAt ℝ b
        (((tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) b) (e₀.symmL ℝ b z)) •
          scalarTensor0 (I := I) b c)
        = ((tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) b) (e₀.symmL ℝ b z)) •
            (e₀.continuousLinearMapAt ℝ b
              (scalarTensor0 (I := I) b c)) := by
          rw [map_smul]
    _ = (z Fin.elim0) •
          ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) c := by
          rw [hscalar, hlmc]
    _ = c • z := hsmul

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarCcLift_jointContMDiffOn_of_jointSmooth
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ}
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ)) :
    JointlySmoothCcTensorFamily g 0 0 U (fun τ => scalarCcLift g (F τ)) := by
  classical
  let Φ : M × ℝ → TotalSpace (TensorRSModel 0 0 ℝ E) (fun z : M => TensorRSSpace 0 0 I z) :=
    fun q => TotalSpace.mk' (TensorRSModel 0 0 ℝ E)
      (E := fun z : M => TensorRSSpace 0 0 I z) q.1
        ((tensor0SSpaceEvalScalar q.1).smulRight
          (scalarTensor0 (I := I) q.1 q.2))
  have hsec (x : M) (t : ℝ) :
      (scalarCcLift g (F t)).toSection x =
        Tensor0SSpace.toRS0 (Tensor0SField.fromScalarField ∞ ((F t).toFun) ((F t).smooth) x) := by
    unfold scalarCcLift
    rfl
  have hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 0 0 ℝ E)) ∞ Φ
      ((Set.univ : Set M) ×ˢ Set.univ) := by
    classical
    refine contMDiffOn_of_locally_contMDiffOn ?_
    rintro ⟨x₀, s₀⟩ ⟨-, -⟩
    refine ⟨(chartAt H x₀).source ×ˢ (Set.univ : Set ℝ),
      (chartAt H x₀).open_source.prod isOpen_univ,
      ⟨mem_chart_source H x₀, Set.mem_univ s₀⟩, ?_⟩
    set α : M := x₀ with hα
    have hsub_eq : ((Set.univ : Set M) ×ˢ Set.univ) ∩
        ((chartAt H α).source ×ˢ (Set.univ : Set ℝ)) =
        (chartAt H α).source ×ˢ Set.univ := by
      ext ⟨y, u⟩
      simp
    rw [hsub_eq]
    intro p₀ hp₀
    have hsource : Φ p₀ ∈ (trivializationAt (TensorRSModel 0 0 ℝ E)
        (fun y : M => TensorRSSpace 0 0 I y) α).source := by
      rw [Bundle.Trivialization.mem_source]
      change p₀.1 ∈ (trivializationAt (Tensor0SModel 0 ℝ E)
          (fun y : M => Tensor0SSpace 0 I y) α).baseSet ∩
          (trivializationAt (Tensor0SModel 0 ℝ E)
            (fun y : M => Tensor0SSpace 0 I y) α).baseSet
      refine ⟨?_, ?_⟩ <;>
        · change p₀.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet
          rw [show (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source from
            TangentBundle.trivializationAt_baseSet (I := I) α]
          exact hp₀.1
    refine (Bundle.Trivialization.contMDiffWithinAt_iff
      (IM := I.prod 𝓘(ℝ, ℝ)) (n := ∞)
      (f := Φ) (s := (chartAt H α).source ×ˢ Set.univ) (x₀ := p₀)
      (e := trivializationAt (TensorRSModel 0 0 ℝ E)
        (fun y : M => TensorRSSpace 0 0 I y) α) hsource).mpr ?_
    constructor
    · exact contMDiffWithinAt_fst
    · have hfib_val : ∀ x ∈ (chartAt H α).source ×ˢ Set.univ,
          (trivializationAt (TensorRSModel 0 0 ℝ E)
            (fun y : M => TensorRSSpace 0 0 I y) α (Φ x)).2 =
          x.2 • (ContinuousLinearMap.id ℝ (Tensor0SModel 0 ℝ E) :
            Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel 0 ℝ E) := by
        intro x hx
        have hb : x.1 ∈ (trivializationAt (Tensor0SModel 0 ℝ E)
            (fun y : M => Tensor0SSpace 0 I y) α).baseSet := by
          change x.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet
          rw [show (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source from
            TangentBundle.trivializationAt_baseSet (I := I) α]
          exact hx.1
        dsimp [Φ]
        rw [trivializationAt_tensor0SBundle_zero_fibre_smulRight (α := α) (b := x.1)
          x.2 hb]
      have hfiber : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, TensorRSModel 0 0 ℝ E) ∞
          (fun x : M × ℝ =>
            x.2 • (ContinuousLinearMap.id ℝ (Tensor0SModel 0 ℝ E) :
              Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel 0 ℝ E))
          ((chartAt H α).source ×ˢ Set.univ) p₀ := by
        have hsmul : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel 0 ℝ E) ∞
            (fun c : ℝ => c • (ContinuousLinearMap.id ℝ (Tensor0SModel 0 ℝ E) :
              Tensor0SModel 0 ℝ E →L[ℝ] Tensor0SModel 0 ℝ E)) :=
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (ContinuousLinearMap.id ℝ (Tensor0SModel 0 ℝ E))).contMDiff
        exact (hsmul.contMDiffAt.comp_contMDiffWithinAt p₀ contMDiffWithinAt_snd)
      refine hfiber.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact hfib_val x hx
      · exact hfib_val p₀ hp₀
  have harg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : M × ℝ => (q.1, (F q.2).toFun q.1))
      ((Set.univ : Set M) ×ˢ U) := by
    have hswap : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : M × ℝ => (q.2, q.1)) ((Set.univ : Set M) ×ˢ U) := by
      simpa using (contMDiffOn_univ.mpr
        (contMDiff_snd.prodMk contMDiff_fst : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun q : M × ℝ => (q.2, q.1)))).mono (by
            intro p hp
            exact Set.mem_univ p)
    have hF' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : M × ℝ => (F q.2).toFun q.1) ((Set.univ : Set M) ×ˢ U) :=
      hF.comp hswap (by intro p hp; exact ⟨hp.2, Set.mem_univ p.1⟩)
    exact (contMDiffOn_fst : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞
      (fun q : M × ℝ => q.1) ((Set.univ : Set M) ×ˢ U)).prodMk hF'
  have hcomp : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 0 0 ℝ E)) ∞
      (fun q : M × ℝ => Φ (q.1, (F q.2).toFun q.1))
      ((Set.univ : Set M) ×ˢ U) :=
    hPhi.comp harg (by intro p hp; exact ⟨Set.mem_univ p.1, Set.mem_univ p.2⟩)
  refine hcomp.congr ?_
  intro q hq
  dsimp [Φ]
  rw [hsec q.1 q.2]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lift_jets_jointContMDiffOn
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g) {U : Set ℝ} (j : ℕ)
    (hLift : JointlySmoothCcTensorFamily g 0 0 U (fun τ => scalarCcLift g (F τ))) :
    JointlySmoothCcTensorFamily g 0 (0 + j) U
      (fun τ => Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F τ))) := by
  induction j with
  | zero =>
      simpa using hLift
  | succ j ih =>
      exact covGrad_step_jointContMDiffOn (I := I) (M := M) g 0 (0 + j)
        (fun t => Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t)))
        U ih

omit [NeZero (Module.finrank ℝ E)] in
private lemma jet_l2Norm_contDiff
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g) (j : ℕ)
    {U : Set ℝ} (a b : ℝ) (hU : Set.Icc a b ⊆ U)
    (hLift : JointlySmoothCcTensorFamily g 0 0 U (fun τ => scalarCcLift g (F τ))) :
    ContinuousOn (fun t : ℝ =>
      ‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))‖ ^ 2)
      (Set.Icc a b) := by
  have hjet : JointlySmoothCcTensorFamily g 0 (0 + j) U
    (fun τ => Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F τ))) := by
    induction j with
    | zero => simpa using hLift
    | succ j ih =>
        exact covGrad_step_jointContMDiffOn (I := I) (M := M) g 0 (0 + j)
          (fun t => Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t)))
          U ih
  have hfib : ContinuousOn (fun p : ℝ × M =>
      riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) p.2
        ((Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F p.1))).toSection p.2))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
    exact fiberNormSq_jointContinuousOn (I := I) (M := M) g 0 (0 + j)
      (fun t => Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))) U
      hU hjet
  have hbridge : (fun t : ℝ =>
        ‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))‖ ^ 2) =
      (fun t : ℝ => ∫ x, riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
          ((Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))).toSection x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
    funext t
    rw [Analysis.Sobolev.norm_sq_eq_integral_riemannianFiberNormSq]
  rw [hbridge]
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hk : IsCompact (Set.univ : Set M) := isCompact_univ
  have hfs : ∀ p, ∀ x, p ∈ Set.Icc a b → x ∉ (Set.univ : Set M) →
      riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
        ((Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F p))).toSection x) = 0 := by
    intro p x hp hx
    exact False.elim (hx (Set.mem_univ x))
  have hfib' : ContinuousOn (Function.uncurry (fun (t : ℝ) (x : M) =>
      riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
        ((Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))).toSection x)))
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
    rw [show Function.uncurry (fun (t : ℝ) (x : M) =>
      riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) x
        ((Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))).toSection x)) =
      (fun p : ℝ × M ↦ riemannianFiberNormSq (I := I) (M := M) g 0 (0 + j) p.2
        ((Analysis.Sobolev.iteratedCovGrad g 0 0 j
          (scalarCcLift g (F p.1))).toSection p.2)) by rfl]
    exact hfib
  simpa using (continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (s := Set.Icc a b) (k := (Set.univ : Set M)) hk hfib' hfs)

private lemma forcingCoeff_sq_bdd_of_tensorHsNorm_bdd
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (F : ℝ → SmoothScalar g) {U : Set ℝ}
    (hfF : ∀ t : ℝ, t ∈ U → smoothToLp (I := I) (M := M) g (F t) = f t)
    (m q : ℕ) (C : ℝ) (_hC : 0 ≤ C)
    {a b : ℝ} (hU : Set.Icc a b ⊆ U) (hbd : ∀ t ∈ Set.Icc a b,
      ‖ccTensorToHs (I := I) (M := M) g 0 (m + q : ℕ) (scalarCcLift g (F t))‖ ≤ C)
    (i : TensorEigenIdx g 0 0) (t : ℝ) (ht : t ∈ Set.Icc a b) :
    tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
      (scalarForcingCoeff (I := I) (M := M) g f i t) ^ 2 ≤
      C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
  have hb := hbd t ht
  have hsq : tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
        ((ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ) (scalarCcLift g (F t))).coeff i) ^ 2 ≤
      ‖ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ) (scalarCcLift g (F t))‖ ^ 2 := by
    rw [ccToHs_norm_sq]
    exact Summable.le_tsum
      (ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ) (scalarCcLift g (F t))).weighted_summable i
      (fun j _ => mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) j ((m + q : ℕ) : ℝ))
        (sq_nonneg _))
  have hbdd_sq : ‖ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ)
        (scalarCcLift g (F t))‖ ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hcoeff_bdd : (ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ)
        (scalarCcLift g (F t))).coeff i ^ 2 ≤
      C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ)) := by
    have hw : 0 < tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) := by
      unfold tensorSobolevWeight
      exact Real.rpow_pos_of_pos (by linarith [tensor_lambda_nonneg (I := I) (M := M) i])
        ((m + q : ℕ) : ℝ)
    calc
      (ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ)
          (scalarCcLift g (F t))).coeff i ^ 2
          ≤ C ^ 2 / tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) := by
            rw [le_div_iff₀ hw]
            calc
              (ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ)
                  (scalarCcLift g (F t))).coeff i ^ 2 * tensorSobolevWeight
                    (I := I) (M := M) i ((m + q : ℕ) : ℝ)
                  ≤ ‖ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ)
                      (scalarCcLift g (F t))‖ ^ 2 := by
                    rw [mul_comm]
                    exact hsq
              _ ≤ C ^ 2 := hbdd_sq
      _ = C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ)) := by
            have hwval : tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) =
                (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((m + q : ℕ) : ℝ) := by
              unfold tensorSobolevWeight
              rfl
            have hx : 0 ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
              linarith [tensor_lambda_nonneg (I := I) (M := M) i]
            rw [hwval, div_eq_mul_inv]
            rw [show ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ ((m + q : ℕ) : ℝ))⁻¹ =
                (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ)) from
              (Real.rpow_neg hx ((m + q : ℕ) : ℝ)).symm]
  have hbridge : scalarForcingCoeff (I := I) (M := M) g f i t =
      (ccTensorToHs (I := I) (M := M) g 0 ((m + q : ℕ) : ℝ) (scalarCcLift g (F t))).coeff i := by
    rw [scalarForcingCoeff_eq_tensorL2Coeff_of_smoothRep (I := I) (M := M) g F hfF i
      (t := t) (hU ht)]
    rfl
  have hwt : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) =
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) := by
    unfold tensorSobolevWeight
    rw [Real.rpow_natCast]
  calc
    tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (scalarForcingCoeff (I := I) (M := M) g f i t) ^ 2
        = (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
            (scalarForcingCoeff (I := I) (M := M) g f i t) ^ 2 := by rw [hwt]
    _ ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
          (C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ))) := by
          rw [hbridge]
          have hnonneg : 0 ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) :=
            Real.rpow_nonneg (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (m : ℝ)
          exact mul_le_mul_of_nonneg_left hcoeff_bdd hnonneg
    _ = C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
          have hx : 0 < 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
            linarith [tensor_lambda_nonneg (I := I) (M := M) i]
          have hcomb : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
                (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ)) =
              (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
            have hL : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
                    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ)) =
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                    ((m : ℝ) + -((m + q : ℕ) : ℝ)) := by
              rw [Real.rpow_add hx (m : ℝ) (-((m + q : ℕ) : ℝ))]
            have hR : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
                    ((m : ℝ) + -((m + q : ℕ) : ℝ)) =
                  (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
              congr 1
              rw [Nat.cast_add]
              ring
            exact hL.trans hR
          calc
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
                (C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ)))
                = C ^ 2 * ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (m : ℝ) *
                    (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-((m + q : ℕ) : ℝ))) := by ring
            _ = C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) := by
                  rw [hcomb]

private lemma tensorHsNorm_uniform_bdd_of_liftJointSmooth
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g) (m : ℕ)
    {U : Set ℝ} {a b : ℝ} (hab : a ≤ b) (hU : Set.Icc a b ⊆ U)
    (hLift : JointlySmoothCcTensorFamily g 0 0 U (fun τ => scalarCcLift g (F τ))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b,
      ‖ccTensorToHs (I := I) (M := M) g 0 (m : ℝ) (scalarCcLift g (F t))‖ ≤ C := by
  classical
  have hjet_bdd (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc a b,
      ‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))‖ ≤ C := by
    have hcont := jet_l2Norm_contDiff (I := I) (M := M) g F j a b hU hLift
    obtain ⟨x, hx, hmax⟩ := IsCompact.exists_isMaxOn isCompact_Icc
      (show (Set.Icc a b).Nonempty by exact ⟨a, by simp [hab]⟩) hcont
    refine ⟨‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F x))‖,
      norm_nonneg _, fun t ht => ?_⟩
    have hb := hmax ht
    have hle : ‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))‖ ≤
        ‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F x))‖ := by
      exact le_of_sq_le_sq hb (norm_nonneg _)
    simpa using hle
  obtain ⟨K, hK, hle⟩ := hs_le_jet (I := I) (M := M) g 0 m
  let B : ℕ → ℝ := fun j => (hjet_bdd j).choose
  have hBnn (j : ℕ) : 0 ≤ B j := (hjet_bdd j).choose_spec.1
  have hjets : ∀ t ∈ Set.Icc a b,
      (∑ j ∈ Finset.range (m + 1),
        ‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))‖) ≤
      ∑ j ∈ Finset.range (m + 1), B j := by
    intro t ht
    exact Finset.sum_le_sum (fun j hj => (hjet_bdd j).choose_spec.2 t ht)
  refine ⟨K * ∑ j ∈ Finset.range (m + 1), B j, ?_, ?_⟩
  · exact mul_nonneg hK (Finset.sum_nonneg (fun j hj => hBnn j))
  · intro t ht
    calc
      ‖ccTensorToHs (I := I) (M := M) g 0 (m : ℝ) (scalarCcLift g (F t))‖
          ≤ K * ∑ j ∈ Finset.range (m + 1),
              ‖Analysis.Sobolev.iteratedCovGrad g 0 0 j (scalarCcLift g (F t))‖ := hle _
      _ ≤ K * ∑ j ∈ Finset.range (m + 1), B j :=
            mul_le_mul_of_nonneg_left (hjets t ht) hK

private lemma uniform_forcing_hspace_of_liftJointSmooth
    (g : SmoothRiemannianMetric I M)
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (F : ℝ → SmoothScalar g) {U : Set ℝ}
    (hfF : ∀ t : ℝ, t ∈ U → smoothToLp (I := I) (M := M) g (F t) = f t)
    {a b : ℝ} (hab : a ≤ b) (hU : Set.Icc a b ⊆ U)
    (hLift : JointlySmoothCcTensorFamily g 0 0 U (fun τ => scalarCcLift g (F τ)))
    (m : ℕ) :
    ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc a b →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (scalarForcingCoeff (I := I) (M := M) g f i t) ^ 2 ≤ Cm i := by
  classical
  obtain ⟨p, _hp, htail_s⟩ := scalar_eigen_tail (I := I) (M := M) g
  set q : ℕ := Nat.ceil p
  have hp_le : p ≤ (q : ℝ) := by
    dsimp [q]
    exact_mod_cast Nat.le_ceil p
  have htail_q : Summable (fun i : TensorEigenIdx g 0 0 =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun i => Real.rpow_nonneg
        (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (-(q : ℝ))) ?_ htail_s
    intro i
    exact Real.rpow_le_rpow_of_exponent_le
      (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (neg_le_neg hp_le)
  obtain ⟨C, hC, hbd⟩ := tensorHsNorm_uniform_bdd_of_liftJointSmooth
    (I := I) (M := M) g F (m + q) hab hU hLift
  refine ⟨fun i => C ^ 2 * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)),
    htail_q.mul_left (C ^ 2), ?_⟩
  intro i t ht
  exact forcingCoeff_sq_bdd_of_tensorHsNorm_bdd (I := I) (M := M) g F hfF m q C hC hU hbd i t ht

end jointSmoothness

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma timeDerivField_jointSmooth
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (r : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => (F s).toFun q.2) q.1)
      (U ×ˢ Set.univ) := by
  classical
  induction r with
  | zero =>
      intro p hp
      have hAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => (F q.1).toFun q.2) p :=
        (hF p hp).contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
      have hAt0 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => iteratedDeriv 0 (fun s : ℝ => (F s).toFun q.2) q.1) p := by
        simpa [iteratedDeriv_zero] using hAt
      exact (ContMDiffAt.contMDiffWithinAt hAt0).mono (by intro q hq; exact Set.mem_univ q)
  | succ r ih =>
      intro p hp
      have hAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => (F s).toFun q.2) q.1) p :=
        (ih p hp).contMDiffAt ((hU.prod isOpen_univ).mem_nhds hp)
      have hder : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => deriv (fun t : ℝ =>
            iteratedDeriv r (fun s : ℝ => (F s).toFun q.2) t) q.1) p :=
        contMDiffAt_partial_deriv_fst (F := fun q : ℝ × M =>
          iteratedDeriv r (fun s : ℝ => (F s).toFun q.2) q.1) (p0 := p) hAt
          (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))
      have hcongr : (fun q : ℝ × M => deriv (fun t : ℝ =>
            iteratedDeriv r (fun s : ℝ => (F s).toFun q.2) t) q.1) =
          (fun q : ℝ × M => iteratedDeriv (r + 1) (fun s : ℝ => (F s).toFun q.2) q.1) := by
        funext q
        rw [iteratedDeriv_succ]
      have hder' : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun q : ℝ × M => iteratedDeriv (r + 1) (fun s : ℝ => (F s).toFun q.2) q.1) p := by
        rw [← hcongr]
        exact hder
      exact (ContMDiffAt.contMDiffWithinAt hder').mono (by intro q hq; exact Set.mem_univ q)

private noncomputable def scalarTimeDerivField
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (r : ℕ) (t : ℝ) : SmoothScalar g :=
  by
    classical
    exact if ht : t ∈ U then
      ⟨fun x => iteratedDeriv r (fun s : ℝ => (F s).toFun x) t,
        by
          show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => iteratedDeriv r (fun s : ℝ => (F s).toFun x) t)
          have hsliceOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
              (fun x : M => iteratedDeriv r (fun s : ℝ => (F s).toFun x) t) Set.univ := by
            have hjoint := timeDerivField_jointSmooth (I := I) (M := M) g F hU hF r
            have hcomp := hjoint.comp
              ((contMDiffOn_const : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ : M => t) Set.univ).prodMk
                (contMDiffOn_id : ContMDiffOn I I ∞ id Set.univ))
              (by intro p hp; exact ⟨ht, Set.mem_univ p⟩)
            rw [show (fun x : M ↦ iteratedDeriv r
              (fun s : ℝ ↦ (F s).toFun x) t) =
                (fun x : M ↦ iteratedDeriv r
                  (fun s : ℝ ↦ (F s).toFun (t, x).2) (t, x).1) by rfl]
            exact hcomp
          exact (contMDiffOn_univ.mp hsliceOn)⟩
    else F t

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma timeDerivField_next_deriv
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (r : ℕ) (x : M) {t : ℝ} (ht : t ∈ U) :
    (scalarTimeDerivField g F hU hF r t).toFun x =
      iteratedDeriv r (fun s : ℝ => (F s).toFun x) t := by
  unfold scalarTimeDerivField
  simp [ht]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma scalarTimeDerivField_zero
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ U) :
    scalarTimeDerivField g F hU hF 0 t = F t := by
  apply SmoothScalar.ext
  funext x
  unfold scalarTimeDerivField
  rw [dite_eq_left ht]
  simp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma timeDerivField_slice_hasDerivAt
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (r : ℕ) (x : M) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s : ℝ => iteratedDeriv r (fun u : ℝ => (F u).toFun x) s)
      (iteratedDeriv (r + 1) (fun u : ℝ => (F u).toFun x) t) t := by
  have hjoint := timeDerivField_jointSmooth (I := I) (M := M) g F hU hF r
  have hAt : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => (F s).toFun q.2) q.1) (t, x) :=
    (hjoint (t, x) ⟨ht, Set.mem_univ x⟩).contMDiffAt
      ((hU.prod isOpen_univ).mem_nhds ⟨ht, Set.mem_univ x⟩)
  have harg : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun v : ℝ => (v, x)) t :=
    contMDiffAt_id.prodMk contMDiffAt_const
  have hcomp := hAt.comp (x := t) harg
  have hcd : ContDiffAt ℝ ∞ (fun v : ℝ => iteratedDeriv r (fun s : ℝ => (F s).toFun x) v) t := by
    rw [show (fun v : ℝ ↦ iteratedDeriv r (fun s : ℝ ↦ (F s).toFun x) v) =
      (fun q ↦ iteratedDeriv r (fun s : ℝ ↦ (F s).toFun q.2) q.1) ∘
        (fun v : ℝ ↦ (v, x)) by rfl]
    exact contMDiffAt_iff_contDiffAt.mp hcomp
  have hd : HasDerivAt (fun v : ℝ => iteratedDeriv r (fun s : ℝ => (F s).toFun x) v)
      (iteratedDeriv (r + 1) (fun s : ℝ => (F s).toFun x) t) t := by
    have hd' := (hcd.differentiableAt (by norm_num : (∞ : WithTop ℕ∞) ≠ 0)).hasDerivAt
    simpa [iteratedDeriv_succ] using hd'
  exact hd

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma deriv_integral_timeDerivField
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (φ : SmoothScalar g) (r : ℕ) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt
      (fun s : ℝ => ∫ x : M, φ.toFun x *
        iteratedDeriv r (fun u : ℝ => (F u).toFun x) s
        ∂(riemannianVolumeMeasure (I := I) (M := M) g))
      (∫ x : M, φ.toFun x *
        iteratedDeriv (r + 1) (fun u : ℝ => (F u).toFun x) t
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) t := by
  classical
  let Fv : ℝ → M → ℝ := fun v x => φ.toFun x *
    iteratedDeriv r (fun u : ℝ => (F u).toFun x) v
  let F' : ℝ → M → ℝ := fun v x => φ.toFun x *
    iteratedDeriv (r + 1) (fun u : ℝ => (F u).toFun x) v
  have hjointr : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv r (fun s : ℝ => (F s).toFun q.2) q.1)
      (U ×ˢ Set.univ) :=
    timeDerivField_jointSmooth (I := I) (M := M) g F hU hF r
  have hjointr1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => iteratedDeriv (r + 1) (fun s : ℝ => (F s).toFun q.2) q.1)
      (U ×ˢ Set.univ) :=
    timeDerivField_jointSmooth (I := I) (M := M) g F hU hF (r + 1)
  have hφcont : Continuous (fun p : ℝ × M => φ.toFun p.2) :=
    φ.smooth.continuous.comp continuous_snd
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  exact hasDerivAt_integral_of_compactSpace (f := Fv) (f' := F') hU
    (hφcont.continuousOn.mul hjointr.continuousOn)
    (hφcont.continuousOn.mul hjointr1.continuousOn)
    (fun u hu x => (timeDerivField_slice_hasDerivAt g F hU hF r x hu).const_mul (φ.toFun x)) ht

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma scalarTimeDerivField_jointContMDiffOn
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (r : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (scalarTimeDerivField g F hU hF r q.1).toFun q.2)
      (U ×ˢ Set.univ) := by
  have hraw := timeDerivField_jointSmooth (I := I) (M := M) g F hU hF r
  refine hraw.congr ?_
  intro q hq
  exact timeDerivField_next_deriv (I := I) (M := M) g F hU hF r q.2 hq.1

private noncomputable def forcingCoeffTimeDeriv
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (_hU : IsOpen U)
    (_hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (i : TensorEigenIdx g 0 0) (r : ℕ) (t : ℝ) : ℝ :=
  ∫ x : M, (scalarEigenFunction g i).toFun x *
    iteratedDeriv r (fun s : ℝ => (F s).toFun x) t
    ∂(riemannianVolumeMeasure (I := I) (M := M) g)

private lemma forcingCoeffTimeDeriv_eq_inner
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (i : TensorEigenIdx g 0 0) (r : ℕ) {t : ℝ} (ht : t ∈ U) :
    forcingCoeffTimeDeriv g F hU hF i r t =
      ⟪scalarEigenFunctionLp g i, smoothToLp (I := I) (M := M) g
        (scalarTimeDerivField g F hU hF r t)⟫_ℝ := by
  calc
    forcingCoeffTimeDeriv g F hU hF i r t
        = ∫ x : M, (scalarEigenFunction g i).toFun x *
            iteratedDeriv r (fun s : ℝ => (F s).toFun x) t
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := rfl
    _ = ∫ x : M, (scalarEigenFunction g i).toFun x *
            (scalarTimeDerivField g F hU hF r t).toFun x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
          apply integral_congr_ae
          filter_upwards with x
          rw [timeDerivField_next_deriv (I := I) (M := M) g F hU hF r x ht]
    _ = ⟪smoothToLp (I := I) (M := M) g (scalarEigenFunction g i),
          smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t)⟫_ℝ :=
          (smoothToLp_inner_eq_integral_mul g (scalarEigenFunction g i)
            (scalarTimeDerivField g F hU hF r t)).symm
    _ = ⟪scalarEigenFunctionLp g i, smoothToLp (I := I) (M := M) g
          (scalarTimeDerivField g F hU hF r t)⟫_ℝ := by
          rfl

private lemma forcingCoeffTimeDeriv_continuousOn
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (i : TensorEigenIdx g 0 0) (r : ℕ) :
    ContinuousOn (fun t : ℝ => forcingCoeffTimeDeriv g F hU hF i r t) U := by
  classical
  have hjoint := timeDerivField_jointSmooth (I := I) (M := M) g F hU hF r
  have hφc : Continuous (fun p : ℝ × M => (scalarEigenFunction g i).toFun p.2) :=
    (scalarEigenFunction g i).smooth.continuous.comp continuous_snd
  have hfib : ContinuousOn (Function.uncurry
      (fun (t : ℝ) (x : M) => (scalarEigenFunction g i).toFun x *
        iteratedDeriv r (fun s : ℝ => (F s).toFun x) t))
      (U ×ˢ (Set.univ : Set M)) := by
    rw [show Function.uncurry
      (fun (t : ℝ) (x : M) => (scalarEigenFunction g i).toFun x *
        iteratedDeriv r (fun s : ℝ => (F s).toFun x) t) =
      (fun p ↦ (scalarEigenFunction g i).toFun p.2) *
        (fun q ↦ iteratedDeriv r (fun s : ℝ ↦ (F s).toFun q.2) q.1) by rfl]
    exact (hφc.continuousOn.mono (by intro p hp; exact Set.mem_univ p)).mul
      hjoint.continuousOn
  have hfs : ∀ p : ℝ, ∀ x : M, p ∈ U → x ∉ (Set.univ : Set M) →
      (scalarEigenFunction g i).toFun x *
        iteratedDeriv r (fun s : ℝ => (F s).toFun x) p = 0 := by
    intro p x hp hx
    exact False.elim (hx (Set.mem_univ x))
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hk : IsCompact (Set.univ : Set M) := isCompact_univ
  have hmain := continuousOn_integral_of_compact_support
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (s := U) (k := (Set.univ : Set M)) hk hfib hfs
  simpa [forcingCoeffTimeDeriv] using hmain

private lemma forcingCoeffTimeDeriv_hasDerivAt
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (i : TensorEigenIdx g 0 0) (r : ℕ) {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun s : ℝ => forcingCoeffTimeDeriv g F hU hF i r s)
      (forcingCoeffTimeDeriv g F hU hF i (r + 1) t) t := by
  have hder := deriv_integral_timeDerivField (I := I) (M := M) g F hU hF
    (scalarEigenFunction g i) r (t := t) ht
  simpa [forcingCoeffTimeDeriv] using hder

private lemma forcingCoeffTimeDeriv_contDiffOn
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (i : TensorEigenIdx g 0 0) (r : ℕ) (N : ℕ) :
    ContDiffOn ℝ (N : ℕ) (fun t : ℝ => forcingCoeffTimeDeriv g F hU hF i r t) U := by
  classical
  let A : ℕ → ℝ → ℝ := fun r t => forcingCoeffTimeDeriv g F hU hF i r t
  have hcontA : ∀ r : ℕ, ContinuousOn (A r) U := by
    intro r
    simpa [A] using forcingCoeffTimeDeriv_continuousOn (I := I) (M := M) g F hU hF i r
  have hderA : ∀ r : ℕ, ∀ t : ℝ, t ∈ U →
      HasDerivAt (A r) (A (r + 1) t) t := by
    intro r t ht
    simpa [A] using forcingCoeffTimeDeriv_hasDerivAt (I := I) (M := M) g F hU hF i r (t := t) ht
  have hmain : ∀ N : ℕ, ∀ r : ℕ, ContDiffOn ℝ (N : ℕ) (A r) U := by
    intro N
    induction N with
    | zero =>
        intro r
        exact contDiffOn_zero.mpr (hcontA r)
    | succ N ih =>
        intro r
        change ContDiffOn ℝ (((N : ℕ∞) + 1)) (A r) U
        rw [contDiffOn_succ_iff_deriv_of_isOpen hU]
        constructor
        · intro t ht
          exact (hderA r t ht).differentiableAt.differentiableWithinAt
        · constructor
          · intro hω
            simp at hω
          · have hcongr : ContDiffOn ℝ (N : ℕ∞) (deriv (A r)) U :=
              (ih (r + 1)).congr (fun t ht => (hderA r t ht).deriv)
            exact hcongr
  simpa [A] using hmain N r

private lemma forcingCoeffTimeDeriv_iteratedDeriv_eq
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (i : TensorEigenIdx g 0 0) (r : ℕ) {t : ℝ} (ht : t ∈ U) :
    iteratedDeriv r (fun s : ℝ => forcingCoeffTimeDeriv g F hU hF i 0 s) t =
      forcingCoeffTimeDeriv g F hU hF i r t := by
  classical
  let A : ℕ → ℝ → ℝ := fun r t => forcingCoeffTimeDeriv g F hU hF i r t
  have hmain : ∀ r : ℕ, ∀ s : ℝ, s ∈ U → iteratedDeriv r (A 0) s = A r s := by
    intro r
    induction r with
    | zero =>
        intro s hs
        simp [A]
    | succ r ih =>
        intro s hs
        rw [iteratedDeriv_succ]
        have heq : (fun u : ℝ => iteratedDeriv r (A 0) u) =ᶠ[𝓝 s] (fun u : ℝ => A r u) := by
          filter_upwards [hU.mem_nhds hs] with u hu
          exact ih u hu
        rw [heq.deriv_eq]
        have hder := forcingCoeffTimeDeriv_hasDerivAt (I := I) (M := M) g F hU hF i r (t := s) hs
        rw [hder.deriv]
  simpa [A] using hmain r t ht

theorem scalarForcedCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (i : TensorEigenIdx g 0 0) (N : ℕ)
    (hcf : ∀ N : ℕ, ContDiffOn ℝ (N : ℕ)
      (fun t : ℝ => scalarForcingCoeff (I := I) (M := M) g f i t) (duhamelDomain U)) :
    ContDiffOn ℝ (N : ℕ) (fun t : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i t)
      (duhamelDomain U) := by
  classical
  set lam_i : ℝ := TensorEigenIdx.lambda (I := I) (M := M) i
  set c : ℝ → ℝ := fun t => scalarForcedCoeff (I := I) (M := M) g u₀ f i t
  set cf : ℝ → ℝ := fun t => scalarForcingCoeff (I := I) (M := M) g f i t
  have hV : IsOpen (duhamelDomain U) := isOpen_duhamelDomain hU
  have hc_eq : ∀ t ∈ duhamelDomain U, deriv c t = -lam_i * c t + cf t := by
    intro t ht
    have hder := scalarForcedCoeff_hasDerivAt (I := I) (M := M) g u₀ hU hf
      (t := t) ht.1 ht.2 i
    rw [hder.deriv]
  have hcf_cd : ∀ N : ℕ, ContDiffOn ℝ (N : ℕ) cf (duhamelDomain U) := by
    intro N
    simpa [cf] using hcf N
  have hdiff : DifferentiableOn ℝ c (duhamelDomain U) := fun t ht =>
    (scalarForcedCoeff_hasDerivAt g u₀ hU hf ht.1 ht.2 i).differentiableAt.differentiableWithinAt
  have hmain : ∀ N : ℕ, ContDiffOn ℝ (N : ℕ) c (duhamelDomain U) := by
    intro N
    induction N with
    | zero =>
      exact contDiffOn_zero.mpr hdiff.continuousOn
    | succ N ih =>
      have hdc : ContDiffOn ℝ (N : ℕ)
          (fun t : ℝ => deriv c t) (duhamelDomain U) := by
        have hcongr : ContDiffOn ℝ (N : ℕ) (fun t : ℝ => -lam_i * c t + cf t)
            (duhamelDomain U) := by
          exact (((contDiffOn_const : ContDiffOn ℝ (N : ℕ)
            (fun _ : ℝ => -lam_i) (duhamelDomain U)).mul ih)).add (hcf_cd N)
        exact hcongr.congr (fun t ht => hc_eq t ht)
      change ContDiffOn ℝ (((N : ℕ∞) + 1)) c (duhamelDomain U)
      rw [contDiffOn_succ_iff_deriv_of_isOpen hV]
      constructor
      · exact hdiff
      · constructor
        · intro hω
          simp at hω
        · exact hdc
  exact hmain N

private lemma iteratedDeriv_scalarForcedCoeff_rec_on
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (i : TensorEigenIdx g 0 0) (j : ℕ)
    {t : ℝ} (ht : 0 < t) (hU0t : Set.Icc (0 : ℝ) t ⊆ U)
    (hcf : ∀ N : ℕ, ContDiffOn ℝ (N : ℕ)
      (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) (duhamelDomain U)) :
    iteratedDeriv (j + 1) (fun s : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t =
      -TensorEigenIdx.lambda (I := I) (M := M) i *
          iteratedDeriv j (fun s : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t +
        iteratedDeriv j (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) t := by
  classical
  set lam_i : ℝ := TensorEigenIdx.lambda (I := I) (M := M) i
  set c : ℝ → ℝ := fun s => scalarForcedCoeff (I := I) (M := M) g u₀ f i s
  set cf : ℝ → ℝ := fun s => scalarForcingCoeff (I := I) (M := M) g f i s
  have htV : t ∈ duhamelDomain U := ⟨ht, hU0t⟩
  have hV : IsOpen (duhamelDomain U) := isOpen_duhamelDomain hU
  have hdc_eq : (fun s : ℝ => deriv c s) =ᶠ[𝓝 t] (fun s : ℝ => -lam_i * c s + cf s) := by
    filter_upwards [hV.mem_nhds htV] with s hs
    have hder := scalarForcedCoeff_hasDerivAt (I := I) (M := M) g u₀ hU hf
      (t := s) hs.1 hs.2 i
    dsimp [c, cf, lam_i]
    rw [hder.deriv]
  have hcd : ContDiffAt ℝ (j : ℕ∞) c t := by
    dsimp [c]
    exact (scalarForcedCoeff_contDiffOn (I := I) (M := M) g u₀ hU hf i j hcf).contDiffAt
      (hV.mem_nhds htV)
  have hcfd : ContDiffAt ℝ (j : ℕ∞) cf t := by
    dsimp [cf]
    exact (hcf j).contDiffAt (hV.mem_nhds htV)
  calc
    iteratedDeriv (j + 1) c t = iteratedDeriv j (deriv c) t := by
      rw [iteratedDeriv_succ']
    _ = iteratedDeriv j (fun s : ℝ => -lam_i * c s + cf s) t :=
      (Filter.EventuallyEq.iteratedDeriv_eq j hdc_eq)
    _ = iteratedDeriv j (fun s : ℝ => -lam_i * c s) t + iteratedDeriv j cf t := by
          have hcsmul : ContDiffAt ℝ (j : ℕ∞) (fun s : ℝ => -lam_i * c s) t := by
            exact (contDiffAt_const.mul hcd)
          rw [iteratedDeriv_fun_add hcsmul hcfd]
    _ = -lam_i * iteratedDeriv j c t + iteratedDeriv j cf t := by
          rw [iteratedDeriv_const_mul (c := -lam_i) hcd]

private lemma summable_scalarEigen_coeff_sq
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    Summable (fun i : TensorEigenIdx g 0 0 => (⟪scalarEigenFunctionLp g i, u₀⟫_ℝ) ^ 2) := by
  simpa only [scalarTensorBasis_apply] using ((scalarTensorBasis g).hasSum_inner_sq u₀).summable

omit [NeZero (Module.finrank ℝ E)] in
private lemma smoothToLp_timeDerivField_continuousOn
    (g : SmoothRiemannianMetric I M) (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    (r : ℕ) :
    ContinuousOn (fun t : ℝ => smoothToLp (I := I) (M := M) g
      (scalarTimeDerivField g F hU hF r t)) U := by
  classical
  intro t₀ ht₀
  rw [ContinuousWithinAt]
  have hnorm_sq_cont : ContinuousOn (fun t : ℝ =>
      ‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
        smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖ ^ 2) U := by
    have hbridge : (fun t : ℝ =>
        ‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
          smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖ ^ 2) =
        (fun t : ℝ => ∫ x : M,
          ((scalarTimeDerivField g F hU hF r t).toFun x -
            (scalarTimeDerivField g F hU hF r t₀).toFun x) ^ 2
          ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
      funext t
      have hsub : smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
            smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀) =
          smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t -
            scalarTimeDerivField g F hU hF r t₀) := by
        exact (smoothToLp (I := I) (M := M) g).map_sub
          (scalarTimeDerivField g F hU hF r t) (scalarTimeDerivField g F hU hF r t₀)
      have hnorm (φ : SmoothScalar g) :
          ‖smoothToLp (I := I) (M := M) g φ‖ ^ 2 =
            ∫ x : M, φ.toFun x ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
        rw [← real_inner_self_eq_norm_sq (smoothToLp (I := I) (M := M) g φ)]
        rw [smoothToLp_inner_eq_integral_mul g φ φ]
        congr 1
        funext x
        ring
      rw [hsub]
      rw [hnorm (scalarTimeDerivField g F hU hF r t - scalarTimeDerivField g F hU hF r t₀)]
      apply integral_congr_ae
      filter_upwards with x
      simp [SmoothScalar.toFun_sub_apply]
    rw [hbridge]
    have hjoint := timeDerivField_jointSmooth (I := I) (M := M) g F hU hF r
    have hc1 : ContinuousOn (fun p : ℝ × M => (scalarTimeDerivField g F hU hF r p.1).toFun p.2)
        (U ×ˢ Set.univ) := by
      refine hjoint.continuousOn.congr ?_
      intro p hp
      exact timeDerivField_next_deriv (I := I) (M := M) g F hU hF r p.2 hp.1
    have hc2 : ContinuousOn (fun p : ℝ × M => (scalarTimeDerivField g F hU hF r t₀).toFun p.2)
        (U ×ˢ Set.univ) := by
      exact ((scalarTimeDerivField g F hU hF r t₀).smooth.continuous.comp continuous_snd).continuousOn.mono
        (by intro p hp; exact Set.mem_univ p)
    have hfib : ContinuousOn (Function.uncurry
        (fun (t : ℝ) (x : M) =>
          ((scalarTimeDerivField g F hU hF r t).toFun x -
            (scalarTimeDerivField g F hU hF r t₀).toFun x) ^ 2))
        (U ×ˢ (Set.univ : Set M)) := by
      change ContinuousOn (fun p : ℝ × M =>
        ((scalarTimeDerivField g F hU hF r p.1).toFun p.2 -
          (scalarTimeDerivField g F hU hF r t₀).toFun p.2) ^ 2)
        (U ×ˢ (Set.univ : Set M))
      exact (hc1.sub hc2).pow 2
    have hfs : ∀ p : ℝ, ∀ x : M, p ∈ U → x ∉ (Set.univ : Set M) →
        ((scalarTimeDerivField g F hU hF r p).toFun x -
          (scalarTimeDerivField g F hU hF r t₀).toFun x) ^ 2 = 0 := by
      intro p x hp hx
      exact False.elim (hx (Set.mem_univ x))
    have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := I) (M := M) g) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
    have hk : IsCompact (Set.univ : Set M) := isCompact_univ
    simpa using (continuousOn_integral_of_compact_support
      (μ := riemannianVolumeMeasure (I := I) (M := M) g)
      (s := U) (k := (Set.univ : Set M)) hk hfib hfs)
  have hsq0 : ‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀) -
        smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖ ^ 2 = 0 := by simp
  have hsq_tendsto : Tendsto (fun t : ℝ =>
      ‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
        smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖ ^ 2)
      (𝓝[U] t₀) (𝓝 0) := by
    have hcw : Tendsto (fun t : ℝ =>
        ‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
          smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖ ^ 2)
        (𝓝[U] t₀) (𝓝 (‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀) -
          smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖ ^ 2)) :=
      hnorm_sq_cont t₀ ht₀
    rw [hsq0] at hcw
    exact hcw
  have hnorm_tendsto : Tendsto (fun t : ℝ =>
      ‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
        smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖)
      (𝓝[U] t₀) (𝓝 0) := by
    have hsqrt : Tendsto (fun t : ℝ => Real.sqrt (
        ‖smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
          smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀)‖ ^ 2))
        (𝓝[U] t₀) (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsqrt
  have hvec : Tendsto (fun t : ℝ =>
      smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t) -
        smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀))
      (𝓝[U] t₀) (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
    simpa only [sub_zero] using hnorm_tendsto
  have hmain : Tendsto (fun t : ℝ =>
      smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t))
      (𝓝[U] t₀) (𝓝 (smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r t₀))) := by
    have := hvec.add (tendsto_const_nhds (x := smoothToLp (I := I) (M := M) g
      (scalarTimeDerivField g F hU hF r t₀)))
    simpa only [sub_add_cancel, zero_add] using this
  exact hmain

private lemma scalarForcedCoeff_weighted_sq_le_of_hspace_on
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hf : ContinuousOn f U)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) (hTU : Set.Icc (0 : ℝ) T ⊆ U)
    (hspace0 : ∀ m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc (0 : ℝ) T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (scalarForcingCoeff (I := I) (M := M) g f i t) ^ 2 ≤ Cm i)
    (m : ℕ) :
    ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc ε T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (scalarForcedCoeff (I := I) (M := M) g u₀ f i t) ^ 2 ≤ Cm i := by
  classical
  obtain ⟨p, _hp, htail_s⟩ := scalar_eigen_tail (I := I) (M := M) g
  set q : ℕ := Nat.ceil p
  have hp_le : p ≤ (q : ℝ) := by
    dsimp [q]
    exact_mod_cast Nat.le_ceil p
  have htail_q : Summable (fun i : TensorEigenIdx g 0 0 =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun i => Real.rpow_nonneg
        (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (-(q : ℝ))) ?_ htail_s
    intro i
    exact Real.rpow_le_rpow_of_exponent_le
      (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (neg_le_neg hp_le)
  obtain ⟨CmF, hCmF, hbmF⟩ := hspace0 m
  obtain ⟨Cdec, hCdec0, hdec⟩ := exists_pow_add_mul_exp_neg_mul_bddAbove ε hε (m + q)
  have hsum_c0 : Summable (fun i : TensorEigenIdx g 0 0 =>
      Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) *
        (⟪scalarEigenFunctionLp g i, u₀⟫_ℝ) ^ 2) := by
    have hd2 := summable_scalarEigen_coeff_sq (I := I) (M := M) g u₀
    refine Summable.of_nonneg_of_le
      (fun i => mul_nonneg (mul_nonneg hCdec0
        (Real.rpow_nonneg (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (-(q : ℝ))))
        (sq_nonneg _)) ?_ (hd2.mul_left Cdec)
    intro i
    have hx1 : (1 : ℝ) ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
      linarith [tensor_lambda_nonneg (I := I) (M := M) i]
    have hle : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    let di : ℝ := ⟪scalarEigenFunctionLp g i, u₀⟫_ℝ
    change Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) * di ^ 2 ≤
      Cdec * di ^ 2
    calc
      Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) *
            di ^ 2
          = Cdec * ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) * di ^ 2) := by ring
      _ ≤ Cdec * ((1 : ℝ) * di ^ 2) := by
            have hle' : (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) * di ^ 2 ≤
                (1 : ℝ) * di ^ 2 :=
              mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left hle' hCdec0
      _ = Cdec * di ^ 2 := by ring
  have hT0 : 0 ≤ T := le_of_lt (lt_trans hε hεT)
  let Cm : TensorEigenIdx g 0 0 → ℝ := fun i =>
    2 * (Cdec * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-(q : ℝ)) *
        (⟪scalarEigenFunctionLp g i, u₀⟫_ℝ) ^ 2) + 2 * T ^ 2 * CmF i
  have hCm_sum : Summable Cm :=
    (hsum_c0.mul_left 2).add (hCmF.mul_left (2 * T ^ 2))
  refine ⟨Cm, hCm_sum, ?_⟩
  intro i t ht
  set lam_i : ℝ := TensorEigenIdx.lambda (I := I) (M := M) i
  set c0 : ℝ := ⟪scalarEigenFunctionLp g i, u₀⟫_ℝ
  set cf : ℝ → ℝ := fun s => scalarForcingCoeff (I := I) (M := M) g f i s
  have ht0 : 0 ≤ t := le_trans (le_of_lt hε) (Set.mem_Icc.mp ht).1
  have htT : t ≤ T := (Set.mem_Icc.mp ht).2
  have hU0t : Set.Icc (0 : ℝ) t ⊆ U := by
    intro s hs
    exact hTU (Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp hs).1, le_trans (Set.mem_Icc.mp hs).2 htT⟩)
  have hcf_cont : ContinuousOn cf U := by
    dsimp [cf]
    change ContinuousOn (fun s : ℝ => ⟪scalarEigenFunctionLp g i, f s⟫_ℝ) U
    exact (innerSL (𝕜 := ℝ)
      (E := Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
      (scalarEigenFunctionLp g i)).continuous.comp_continuousOn hf
  have hcf2_cont : ContinuousOn (fun s : ℝ => cf s ^ 2) U := hcf_cont.pow 2
  have hsplit : scalarForcedCoeff (I := I) (M := M) g u₀ f i t =
      Real.exp (-lam_i * t) * c0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s := by
    have hF := scalarForcedCoeff_eq_exp_integral (I := I) (M := M) g u₀ hf ht0 hU0t i
    dsimp [c0, cf, lam_i] at hF ⊢
    rw [hF]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hexp : Real.exp (-lam_i * t) * Real.exp (lam_i * s) =
        Real.exp (-lam_i * (t - s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    dsimp
    rw [← mul_assoc, hexp]
  have hcs : (∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2 ≤
      T * ∫ s in (0 : ℝ)..T, cf s ^ 2 := by
    have harg : Continuous (fun s : ℝ => -lam_i * (t - s)) := by fun_prop
    have hgcont : ContinuousOn (fun s : ℝ => Real.exp (-lam_i * (t - s)) * cf s) U := by
      exact ((Real.continuous_exp.comp harg).continuousOn).mul hcf_cont
    have hgcont_Icc : ContinuousOn (fun s : ℝ => Real.exp (-lam_i * (t - s)) * cf s)
        (Set.Icc (0 : ℝ) t) := hgcont.mono hU0t
    have hg2b_Icc : ContinuousOn (fun s : ℝ => (Real.exp (-lam_i * (t - s)) * cf s) ^ 2)
        (Set.Icc (0 : ℝ) t) := hgcont_Icc.pow 2
    have hCS := DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.weighted_cauchy_schwarz_on
      (a := (0 : ℝ)) (b := t) ht0
      (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (0 : ℝ) t))
      hgcont_Icc (by intro x hx; simp)
    have hb3 : (∫ s in (0 : ℝ)..t, (Real.exp (-lam_i * (t - s)) * cf s) ^ 2) ≤
        ∫ s in (0 : ℝ)..t, cf s ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ ?_
      · exact hg2b_Icc.intervalIntegrable_of_Icc ht0
      · exact (hcf2_cont.mono hU0t).intervalIntegrable_of_Icc ht0
      · intro s hs
        have hsI : s ∈ Set.Icc (0 : ℝ) t := by simpa [Set.uIcc_of_le ht0] using hs
        have hle : Real.exp (-lam_i * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have hlam : 0 ≤ lam_i := by dsimp [lam_i]; exact tensor_lambda_nonneg (I := I) (M := M) i
            have hs_le : s ≤ t := (Set.mem_Icc.mp hsI).2
            have hneg : -lam_i * (t - s) ≤ 0 := by nlinarith
            linarith)
        have hle2 : (Real.exp (-lam_i * (t - s)) * cf s) ^ 2 ≤ cf s ^ 2 := by
          calc
            (Real.exp (-lam_i * (t - s)) * cf s) ^ 2
                = Real.exp (-lam_i * (t - s)) ^ 2 * cf s ^ 2 := by ring
            _ ≤ (1 : ℝ) * cf s ^ 2 := by
                  exact mul_le_mul_of_nonneg_right
                    (by simpa using (pow_le_pow_left₀ (Real.exp_pos _).le hle 2)) (sq_nonneg _)
            _ = cf s ^ 2 := by ring
        exact hle2
    calc
      (∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2
          ≤ (∫ s in (0 : ℝ)..t, (1 : ℝ)) *
              ∫ s in (0 : ℝ)..t, (Real.exp (-lam_i * (t - s)) * cf s) ^ 2 := by
            simpa using hCS
      _ = t * ∫ s in (0 : ℝ)..t, (Real.exp (-lam_i * (t - s)) * cf s) ^ 2 := by
            have hone : (∫ s in (0 : ℝ)..t, (1 : ℝ)) = t := by
              simp [intervalIntegral.integral_const]
            rw [hone]
      _ ≤ t * ∫ s in (0 : ℝ)..t, cf s ^ 2 := by
            exact mul_le_mul_of_nonneg_left hb3 (by positivity)
      _ ≤ T * ∫ s in (0 : ℝ)..t, cf s ^ 2 := by
            exact mul_le_mul_of_nonneg_right htT
              (intervalIntegral.integral_nonneg ht0 (fun x hx => sq_nonneg _))
      _ ≤ T * ∫ s in (0 : ℝ)..T, cf s ^ 2 := by
            have hmono : (∫ s in (0 : ℝ)..t, cf s ^ 2) ≤ (∫ s in (0 : ℝ)..T, cf s ^ 2) :=
              intervalIntegral.integral_mono_interval (c := (0 : ℝ)) (d := T) (a := (0 : ℝ)) (b := t)
                (by norm_num) ht0 htT
                (by filter_upwards with x; exact sq_nonneg _)
                ((hcf2_cont.mono hTU).intervalIntegrable_of_Icc hT0)
            exact mul_le_mul_of_nonneg_left hmono (by positivity)
  have hA : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (Real.exp (-lam_i * t) * c0) ^ 2 ≤
      Cdec * (1 + lam_i) ^ (-(q : ℝ)) * c0 ^ 2 := by
    have hw : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) = (1 + lam_i) ^ (m : ℝ) := by
      unfold tensorSobolevWeight
      rw [Real.rpow_natCast]
    have hdec' : (1 + lam_i) ^ (m + q : ℕ) * Real.exp (-(2 * ε * lam_i)) ≤ Cdec := by
      exact hdec lam_i (tensor_lambda_nonneg (I := I) (M := M) i)
    have hE : Real.exp (-(2 * lam_i * t)) ≤ Real.exp (-(2 * ε * lam_i)) :=
      Real.exp_le_exp.mpr (by
        have hlam : 0 ≤ lam_i := tensor_lambda_nonneg (I := I) (M := M) i
        have hεt : ε ≤ t := (Set.mem_Icc.mp ht).1
        nlinarith)
    have hxpos : 0 < 1 + lam_i := by linarith [tensor_lambda_nonneg (I := I) (M := M) i]
    have hwq : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) =
        tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
          (1 + lam_i) ^ (-(q : ℝ)) := by
      unfold tensorSobolevWeight
      rw [← Real.rpow_add hxpos]
      congr 1
      push_cast
      ring
    have hexp2 : Real.exp (-lam_i * t) ^ 2 = Real.exp (-(2 * lam_i * t)) := by
      rw [← Real.exp_nat_mul (x := -lam_i * t) (n := 2)]
      congr 1
      ring
    calc
      tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (Real.exp (-lam_i * t) * c0) ^ 2
          = tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
              (1 + lam_i) ^ (-(q : ℝ)) * (Real.exp (-lam_i * t) ^ 2 * c0 ^ 2) := by
            rw [hwq, mul_pow]
      _ = tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
              (1 + lam_i) ^ (-(q : ℝ)) * (Real.exp (-(2 * lam_i * t)) * c0 ^ 2) := by
            rw [hexp2]
      _ ≤ tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
              (1 + lam_i) ^ (-(q : ℝ)) * (Real.exp (-(2 * ε * lam_i)) * c0 ^ 2) := by
            have hE' : Real.exp (-(2 * lam_i * t)) * c0 ^ 2 ≤
                Real.exp (-(2 * ε * lam_i)) * c0 ^ 2 :=
              mul_le_mul_of_nonneg_right hE (sq_nonneg c0)
            have hnn : 0 ≤ tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
                (1 + lam_i) ^ (-(q : ℝ)) :=
              mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i ((m + q : ℕ) : ℝ))
                (Real.rpow_nonneg (by linarith) (-(q : ℝ)))
            exact mul_le_mul_of_nonneg_left hE' hnn
      _ = tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
            (1 + lam_i) ^ (-(q : ℝ)) * Real.exp (-(2 * ε * lam_i)) * c0 ^ 2 := by ring
      _ ≤ Cdec * (1 + lam_i) ^ (-(q : ℝ)) * c0 ^ 2 := by
            have hnn : 0 ≤ (1 + lam_i) ^ (-(q : ℝ)) * c0 ^ 2 :=
              mul_nonneg (Real.rpow_nonneg (by linarith) (-(q : ℝ))) (sq_nonneg c0)
            have hdec'' : tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
                Real.exp (-(2 * ε * lam_i)) ≤ Cdec := by
              unfold tensorSobolevWeight
              rw [Real.rpow_natCast]
              exact hdec'
            calc
              tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
                  (1 + lam_i) ^ (-(q : ℝ)) * Real.exp (-(2 * ε * lam_i)) * c0 ^ 2
                  = (tensorSobolevWeight (I := I) (M := M) i ((m + q : ℕ) : ℝ) *
                      Real.exp (-(2 * ε * lam_i))) * ((1 + lam_i) ^ (-(q : ℝ)) * c0 ^ 2) := by ring
              _ ≤ Cdec * ((1 + lam_i) ^ (-(q : ℝ)) * c0 ^ 2) :=
                    mul_le_mul_of_nonneg_right hdec'' hnn
              _ = Cdec * (1 + lam_i) ^ (-(q : ℝ)) * c0 ^ 2 := by ring
  have hB : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2 ≤ T ^ 2 * CmF i := by
    have hw : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) = (1 + lam_i) ^ (m : ℝ) := by
      unfold tensorSobolevWeight
      rw [Real.rpow_natCast]
    have hw1 : 0 ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) := by
      exact tensorSobolevWeight_nonneg (I := I) (M := M) i (m : ℝ)
    calc
      tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2
          ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * (T * ∫ s in (0 : ℝ)..T, cf s ^ 2) := by
            exact mul_le_mul_of_nonneg_left hcs hw1
      _ = T * (tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * ∫ s in (0 : ℝ)..T, cf s ^ 2) := by ring
      _ ≤ T * (T * CmF i) := by
            have hle : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * ∫ s in (0 : ℝ)..T, cf s ^ 2 ≤
                T * CmF i := by
              have hbm : ∀ s ∈ Set.Icc (0 : ℝ) T, tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * cf s ^ 2 ≤ CmF i := by
                intro s hs
                exact hbmF i s hs
              calc
                tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * ∫ s in (0 : ℝ)..T, cf s ^ 2
                    = ∫ s in (0 : ℝ)..T, tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * cf s ^ 2 := by
                      rw [intervalIntegral.integral_const_mul]
                _ ≤ ∫ s in (0 : ℝ)..T, CmF i := by
                      refine intervalIntegral.integral_mono_on hT0 ?_ ?_ ?_
                      · exact ((continuous_const.continuousOn : ContinuousOn
                            (fun _ : ℝ => tensorSobolevWeight (I := I) (M := M) i (m : ℝ))
                            (Set.Icc (0 : ℝ) T)).mul (hcf2_cont.mono hTU)).intervalIntegrable_of_Icc hT0
                      · exact continuous_const.intervalIntegrable (0 : ℝ) T
                      · intro s hs
                        exact hbm s (by simpa [Set.uIcc_of_le hT0] using hs)
                _ = T * CmF i := by
                      simp [intervalIntegral.integral_const]
            exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = T ^ 2 * CmF i := by ring
  have hsq : (Real.exp (-lam_i * t) * c0 +
        ∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2 ≤
      2 * ((Real.exp (-lam_i * t) * c0) ^ 2 +
        (∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2) := by
    nlinarith only [sq_nonneg (Real.exp (-lam_i * t) * c0 -
      ∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s)]
  have hw1 : 0 ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) :=
    tensorSobolevWeight_nonneg (I := I) (M := M) i (m : ℝ)
  calc
    tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (scalarForcedCoeff (I := I) (M := M) g u₀ f i t) ^ 2
        = tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (Real.exp (-lam_i * t) * c0 +
              ∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2 := by
          rw [hsplit]
    _ ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (2 * ((Real.exp (-lam_i * t) * c0) ^ 2 +
            (∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2)) := by
          exact mul_le_mul_of_nonneg_left hsq hw1
    _ = 2 * (tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (Real.exp (-lam_i * t) * c0) ^ 2 +
          tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (∫ s in (0 : ℝ)..t, Real.exp (-lam_i * (t - s)) * cf s) ^ 2) := by ring
    _ ≤ 2 * (Cdec * (1 + lam_i) ^ (-(q : ℝ)) * c0 ^ 2 + T ^ 2 * CmF i) := by
          exact mul_le_mul_of_nonneg_left (add_le_add hA hB) (by norm_num)
    _ = Cm i := by
          dsimp [Cm]
          ring

private lemma scalarForcedCoeff_weighted_deriv_sq_le_of_hspace_on
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    {ε T : ℝ} (hε : 0 < ε) (_hεT : ε < T) (hTU : Set.Icc (0 : ℝ) T ⊆ U)
    (hcf : ∀ i : TensorEigenIdx g 0 0, ∀ N : ℕ, ContDiffOn ℝ (N : ℕ)
      (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) (duhamelDomain U))
    (hspace : ∀ r m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc (0 : ℝ) T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv r (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) t) ^ 2 ≤ Cm i)
    {j : ℕ} (hj : 0 < j)
    (hprev : ∀ m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc ε T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv (j - 1) (fun s : ℝ =>
            scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t) ^ 2 ≤ Cm i)
    (m : ℕ) :
    ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc ε T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv j (fun s : ℝ =>
            scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t) ^ 2 ≤ Cm i := by
  classical
  obtain ⟨Cm1, hCm1, hbm1⟩ := hprev (m + 2)
  obtain ⟨Cm2, hCm2, hbm2⟩ := hspace (j - 1) m
  let Cm : TensorEigenIdx g 0 0 → ℝ := fun i => 2 * Cm1 i + 2 * Cm2 i
  have hCm_sum : Summable Cm := (hCm1.mul_left 2).add (hCm2.mul_left 2)
  refine ⟨Cm, hCm_sum, ?_⟩
  intro i t ht
  set lam_i : ℝ := TensorEigenIdx.lambda (I := I) (M := M) i
  set c : ℝ → ℝ := fun s => scalarForcedCoeff (I := I) (M := M) g u₀ f i s
  set cf : ℝ → ℝ := fun s => scalarForcingCoeff (I := I) (M := M) g f i s
  have ht_pos : 0 < t := lt_of_lt_of_le hε (Set.mem_Icc.mp ht).1
  have hU0t : Set.Icc (0 : ℝ) t ⊆ U := by
    intro s hs
    exact hTU (Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp hs).1, le_trans (Set.mem_Icc.mp hs).2 (Set.mem_Icc.mp ht).2⟩)
  have hrec := iteratedDeriv_scalarForcedCoeff_rec_on (I := I) (M := M) g u₀ hU hf i (j - 1)
    (t := t) ht_pos hU0t (hcf i)
  have hj1 : j - 1 + 1 = j := by omega
  have hrec' : iteratedDeriv j c t =
      -lam_i * iteratedDeriv (j - 1) c t + iteratedDeriv (j - 1) cf t := by
    simpa [c, cf, lam_i, hj1] using hrec
  have hsq : (-lam_i * iteratedDeriv (j - 1) c t + iteratedDeriv (j - 1) cf t) ^ 2 ≤
      2 * (lam_i ^ 2 * (iteratedDeriv (j - 1) c t) ^ 2) +
        2 * (iteratedDeriv (j - 1) cf t) ^ 2 := by
    nlinarith only [sq_nonneg (lam_i * iteratedDeriv (j - 1) c t +
      iteratedDeriv (j - 1) cf t)]
  have hw : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * lam_i ^ 2 ≤
      tensorSobolevWeight (I := I) (M := M) i (m + 2 : ℕ) := by
    have hlam : lam_i ^ 2 ≤ (1 + lam_i) ^ 2 := by
      have h0 : 0 ≤ lam_i := tensor_lambda_nonneg (I := I) (M := M) i
      exact pow_le_pow_left₀ h0 (by linarith) 2
    have hw' : tensorSobolevWeight (I := I) (M := M) i (m + 2 : ℕ) =
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) * (1 + lam_i) ^ 2 := by
      unfold tensorSobolevWeight
      rw [Real.rpow_natCast]
      rw [pow_add]
      rw [Real.rpow_natCast]
    rw [hw']
    exact mul_le_mul_of_nonneg_left hlam
      (tensorSobolevWeight_nonneg (I := I) (M := M) i (m : ℝ))
  have h1 : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (2 * (lam_i ^ 2 * (iteratedDeriv (j - 1) c t) ^ 2)) ≤
      2 * (tensorSobolevWeight (I := I) (M := M) i (m + 2 : ℕ) *
        (iteratedDeriv (j - 1) c t) ^ 2) := by
    have hle : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (lam_i ^ 2 * (iteratedDeriv (j - 1) c t) ^ 2) ≤
        tensorSobolevWeight (I := I) (M := M) i (m + 2 : ℕ) *
          (iteratedDeriv (j - 1) c t) ^ 2 := by
      simpa [mul_assoc] using (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
    nlinarith only [hle]
  have h2 : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (2 * (iteratedDeriv (j - 1) cf t) ^ 2) ≤ 2 * Cm2 i := by
    have ht0T : t ∈ Set.Icc (0 : ℝ) T :=
      Set.mem_Icc.mpr ⟨le_trans (le_of_lt hε) (Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2⟩
    have hb := hbm2 i t ht0T
    nlinarith only [hb]
  calc
    tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
        (iteratedDeriv j (fun s : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t) ^ 2
        = tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j c t) ^ 2 := by rfl
    _ = tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (-lam_i * iteratedDeriv (j - 1) c t + iteratedDeriv (j - 1) cf t) ^ 2 := by
          rw [hrec']
    _ ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (2 * (lam_i ^ 2 * (iteratedDeriv (j - 1) c t) ^ 2) +
            2 * (iteratedDeriv (j - 1) cf t) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hsq
            (tensorSobolevWeight_nonneg (I := I) (M := M) i (m : ℝ))
    _ ≤ 2 * (tensorSobolevWeight (I := I) (M := M) i (m + 2 : ℕ) *
            (iteratedDeriv (j - 1) c t) ^ 2) + 2 * Cm2 i := by
          nlinarith only [h1, h2]
    _ ≤ 2 * Cm1 i + 2 * Cm2 i := by
          have hb := hbm1 i t ht
          have hb' : tensorSobolevWeight (I := I) (M := M) i (m + 2 : ℕ) *
              (iteratedDeriv (j - 1) c t) ^ 2 ≤ Cm1 i := by
            simpa [c] using hb
          nlinarith only [hb']
    _ = Cm i := by
          rfl

private lemma hderiv_of_hspace_on
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    {U : Set ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) (hTU : Set.Icc (0 : ℝ) T ⊆ U)
    (hcf : ∀ i : TensorEigenIdx g 0 0, ∀ N : ℕ, ContDiffOn ℝ (N : ℕ)
      (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) (duhamelDomain U))
    (hspace : ∀ r m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc (0 : ℝ) T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv r (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) t) ^ 2 ≤ Cm i) :
    ∀ j m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc ε T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv j (fun s : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t) ^ 2 ≤ Cm i := by
  intro j
  induction j with
  | zero =>
      intro m
      exact scalarForcedCoeff_weighted_sq_le_of_hspace_on (I := I) (M := M) g u₀ hf hε hεT hTU
        (fun m => hspace 0 m) m
  | succ j ih =>
      intro m
      exact scalarForcedCoeff_weighted_deriv_sq_le_of_hspace_on (I := I) (M := M) g u₀ hU hf hε hεT hTU hcf hspace
        (by omega : 0 < j + 1) (fun m => ih m) m

private lemma forcingCoeff_contDiffOn_of_jointSmoothForcing
    (g : SmoothRiemannianMetric I M)
    (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hfF : ∀ t : ℝ, t ∈ U → smoothToLp (I := I) (M := M) g (F t) = f t)
    (i : TensorEigenIdx g 0 0) (N : ℕ) :
    ContDiffOn ℝ (N : ℕ)
      (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) (duhamelDomain U) := by
  classical
  have hA : ContDiffOn ℝ (N : ℕ)
      (fun s : ℝ => forcingCoeffTimeDeriv g F hU hF i 0 s) (duhamelDomain U) :=
    (forcingCoeffTimeDeriv_contDiffOn (I := I) (M := M) g F hU hF i 0 N).mono duhamelDomain_subset
  refine hA.congr ?_
  intro s hs
  calc
    scalarForcingCoeff (I := I) (M := M) g f i s = ⟪scalarEigenFunctionLp g i, f s⟫_ℝ := rfl
    _ = ⟪scalarEigenFunctionLp g i, smoothToLp (I := I) (M := M) g (F s)⟫_ℝ := by
          rw [hfF s (duhamelDomain_subset hs)]
    _ = forcingCoeffTimeDeriv g F hU hF i 0 s := by
          rw [forcingCoeffTimeDeriv_eq_inner (I := I) (M := M) g F hU hF i 0 (t := s) (duhamelDomain_subset hs)]
          rw [scalarTimeDerivField_zero (I := I) (M := M) g F hU hF (duhamelDomain_subset hs)]

private lemma hspace_of_jointSmoothForcing
    (g : SmoothRiemannianMetric I M)
    (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hfF : ∀ t : ℝ, t ∈ U → smoothToLp (I := I) (M := M) g (F t) = f t)
    {T : ℝ} (hT : 0 ≤ T) (hTU : Set.Icc (0 : ℝ) T ⊆ U) :
    ∀ r m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc (0 : ℝ) T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv r (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) t) ^ 2 ≤ Cm i := by
  classical
  intro r m
  obtain ⟨Cm, hCm, hb⟩ := uniform_forcing_hspace_of_liftJointSmooth (I := I) (M := M) g
    (f := fun s : ℝ => smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF r s))
    (F := scalarTimeDerivField g F hU hF r)
    (hfF := by intro t ht; rfl)
    (a := (0 : ℝ)) (b := T) hT hTU
    (hLift := scalarCcLift_jointContMDiffOn_of_jointSmooth (I := I) (M := M) g
      (scalarTimeDerivField g F hU hF r) (scalarTimeDerivField_jointContMDiffOn g F hU hF r))
    m
  refine ⟨Cm, hCm, ?_⟩
  intro i t ht
  have hb' : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
      (forcingCoeffTimeDeriv g F hU hF i r t) ^ 2 ≤ Cm i := by
    have hbrid := forcingCoeffTimeDeriv_eq_inner (I := I) (M := M) g F hU hF i r (t := t) (hTU ht)
    simpa [scalarForcingCoeff, hbrid] using hb i t ht
  have hcf_eq : ∀ s : ℝ, s ∈ U →
      scalarForcingCoeff (I := I) (M := M) g f i s = forcingCoeffTimeDeriv g F hU hF i 0 s := by
    intro s hs
    calc
      scalarForcingCoeff (I := I) (M := M) g f i s = ⟪scalarEigenFunctionLp g i, f s⟫_ℝ := rfl
      _ = ⟪scalarEigenFunctionLp g i, smoothToLp (I := I) (M := M) g (F s)⟫_ℝ := by rw [hfF s hs]
      _ = forcingCoeffTimeDeriv g F hU hF i 0 s := by
            rw [forcingCoeffTimeDeriv_eq_inner (I := I) (M := M) g F hU hF i 0 (t := s) hs]
            rw [scalarTimeDerivField_zero (I := I) (M := M) g F hU hF hs]
  have hid : iteratedDeriv r (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) t =
      forcingCoeffTimeDeriv g F hU hF i r t := by
    have heq : (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) =ᶠ[𝓝 t]
        (fun s : ℝ => forcingCoeffTimeDeriv g F hU hF i 0 s) := by
      filter_upwards [hU.mem_nhds (hTU ht)] with s hs
      exact hcf_eq s hs
    calc
      iteratedDeriv r (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) t
          = iteratedDeriv r (fun s : ℝ => forcingCoeffTimeDeriv g F hU hF i 0 s) t :=
            heq.iteratedDeriv_eq r
      _ = forcingCoeffTimeDeriv g F hU hF i r t :=
            forcingCoeffTimeDeriv_iteratedDeriv_eq (I := I) (M := M) g F hU hF i r (t := t) (hTU ht)
  rw [hid]
  exact hb'

private lemma forcedFlow_hderiv_of_jointSmoothForcing
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContinuousOn f U) (hfF : ∀ t : ℝ, t ∈ U → smoothToLp (I := I) (M := M) g (F t) = f t)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) (hTU : Set.Icc (0 : ℝ) T ⊆ U) :
    ∀ j m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc ε T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv j (fun s : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t) ^ 2 ≤ Cm i := by
  classical
  have hT : 0 ≤ T := le_of_lt (lt_trans hε hεT)
  have hcf : ∀ i : TensorEigenIdx g 0 0, ∀ N : ℕ, ContDiffOn ℝ (N : ℕ)
      (fun s : ℝ => scalarForcingCoeff (I := I) (M := M) g f i s) (duhamelDomain U) := by
    intro i N
    exact forcingCoeff_contDiffOn_of_jointSmoothForcing (I := I) (M := M) g F hU hF hfF i N
  exact hderiv_of_hspace_on (I := I) (M := M) g u₀ hU hf hε hεT hTU hcf
    (hspace_of_jointSmoothForcing (I := I) (M := M) g F hU hF hfF hT hTU)

omit [NeZero (Module.finrank ℝ E)] in
private lemma summable_abs_mul_hsWeight_of_weighted
    (g : SmoothRiemannianMetric I M)
    (d : TensorEigenIdx g 0 0 → ℝ)
    {p : ℝ} (hp : 0 < p)
    (htail : Summable (fun i : TensorEigenIdx g 0 0 =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (-p)))
    (hd : Summable (fun i : TensorEigenIdx g 0 0 =>
      tensorSobolevWeight (I := I) (M := M) i
        ((Nat.ceil (((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) + p) : ℕ) : ℝ) * (d i) ^ 2)) :
    Summable (fun i : TensorEigenIdx g 0 0 =>
      |d i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^
        (((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ) / 2)) := by
  classical
  let N₀ : ℕ := Module.finrank ℝ E / 2 + 1
  let σ : ℝ := (N₀ : ℝ)
  let Mc : ℕ := Nat.ceil (σ + p)
  have hM : σ + p ≤ (Mc : ℝ) := by
    dsimp [Mc]
    exact (Nat.ceil_le.mp (le_rfl : (Nat.ceil (σ + p) : ℕ) ≤ Nat.ceil (σ + p)))
  have hM0 : 0 ≤ (Mc : ℝ) := by positivity
  have htailM : Summable (fun i : TensorEigenIdx g 0 0 =>
      (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ - (Mc : ℝ))) := by
    refine Summable.of_nonneg_of_le
      (fun i => Real.rpow_nonneg (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) _) ?_ htail
    intro i
    have hx1 : 1 ≤ 1 + TensorEigenIdx.lambda (I := I) (M := M) i := by
      linarith [tensor_lambda_nonneg (I := I) (M := M) i]
    have hle : σ - (Mc : ℝ) ≤ -p := by
      linarith [hM]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hle
  have hdM : Summable (fun i : TensorEigenIdx g 0 0 =>
      tensorSobolevWeight (I := I) (M := M) i (Mc : ℝ) * (d i) ^ 2) := by
    dsimp [Mc, σ, N₀]
    exact hd
  have hAMGM (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
    nlinarith only [sq_nonneg (a - b)]
  have hmain (i : TensorEigenIdx g 0 0) :
      |d i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2) ≤
        (tensorSobolevWeight (I := I) (M := M) i (Mc : ℝ) * (d i) ^ 2 +
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ - (Mc : ℝ))) / 2 := by
    let x : ℝ := 1 + TensorEigenIdx.lambda (I := I) (M := M) i
    have hx0 : 0 < x := by
      dsimp [x]
      linarith [tensor_lambda_nonneg (I := I) (M := M) i]
    have hw : tensorSobolevWeight (I := I) (M := M) i (Mc : ℝ) = x ^ (Mc : ℝ) := by
      unfold tensorSobolevWeight
      rw [Real.rpow_natCast]
    have hsplit : x ^ (σ / 2) = x ^ ((Mc : ℝ) / 2) * x ^ ((σ - (Mc : ℝ)) / 2) := by
      rw [← Real.rpow_add hx0]
      congr 1
      field_simp
      ring_nf
    calc
      |d i| * x ^ (σ / 2)
          = (|d i| * x ^ ((Mc : ℝ) / 2)) * (x ^ ((σ - (Mc : ℝ)) / 2)) := by
            rw [hsplit]
            ring
      _ ≤ ((|d i| * x ^ ((Mc : ℝ) / 2)) ^ 2 + (x ^ ((σ - (Mc : ℝ)) / 2)) ^ 2) / 2 := by
            exact hAMGM (|d i| * x ^ ((Mc : ℝ) / 2)) (x ^ ((σ - (Mc : ℝ)) / 2))
      _ = (x ^ (Mc : ℝ) * (d i) ^ 2 + x ^ (σ - (Mc : ℝ))) / 2 := by
            rw [mul_pow, sq_abs]
            rw [rpow_sq_eq hx0.le ((Mc : ℝ) / 2)]
            rw [rpow_sq_eq hx0.le ((σ - (Mc : ℝ)) / 2)]
            ring_nf
      _ = (tensorSobolevWeight (I := I) (M := M) i (Mc : ℝ) * (d i) ^ 2 +
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ - (Mc : ℝ))) / 2 := by
            rw [hw]
  exact Summable.of_nonneg_of_le
    (fun i => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg
      (by linarith [tensor_lambda_nonneg (I := I) (M := M) i]) (σ / 2)))
    hmain ((hdM.add htailM).div_const 2)

/-- Conditions on the time modes used to reconstruct a smooth forced heat flow
on a closed interval of positive times. -/
structure ScalarForcedRegularity (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g)) (U : Set ℝ) (ε T : ℝ) : Prop where
  isOpen : IsOpen U
  continuous : ContinuousOn f U
  pos : 0 < ε
  lt : ε < T
  subset : Icc 0 T ⊆ U
  forcing : ∀ i : TensorEigenIdx g 0 0, ∀ n : ℕ, ContDiffOn ℝ (n : ℕ)
    (fun t => scalarForcingCoeff g f i t) (duhamelDomain U)
  bounds : ∀ j m : ℕ, ∃ B : TensorEigenIdx g 0 0 → ℝ, Summable B ∧
    ∀ i t, t ∈ Icc ε T → tensorSobolevWeight i (m : ℝ) *
      (iteratedDeriv j (fun s => scalarForcedCoeff g u₀ f i s) t) ^ 2 ≤ B i

namespace ScalarForcedRegularity

variable {g : SmoothRiemannianMetric I M} {u₀ : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
  {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure I M g)} {U : Set ℝ} {ε T : ℝ}

theorem smooth (h : ScalarForcedRegularity g u₀ f U ε T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarForcedFlow g u₀ f q.1 q.2) (Icc ε T ×ˢ univ) := by
  rw [contMDiffOn_infty]
  intro N
  exact scalar_path_recon g (scalar_eigen_tail g) h.lt N
    (fun i s => scalarForcedCoeff g u₀ f i s) (isOpen_duhamelDomain h.isOpen)
    (Icc_subset_duhamelDomain h.pos h.subset)
    (fun i => scalarForcedCoeff_contDiffOn g u₀ h.isOpen h.continuous i N (h.forcing i))
    (fun j _ m => h.bounds j m)

def slice (h : ScalarForcedRegularity g u₀ f U ε T) {t : ℝ} (ht : t ∈ Icc ε T) :
    SmoothScalar g :=
  ⟨scalarForcedFlow g u₀ f t, by
    have hcomp := h.smooth.comp
      ((contMDiffOn_const : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ : M => t) univ).prodMk
        (contMDiffOn_id : ContMDiffOn I I ∞ id univ))
      (fun p _ => ⟨ht, mem_univ p⟩)
    exact contMDiffOn_univ.mp hcomp⟩

theorem smoothToLp_slice (h : ScalarForcedRegularity g u₀ f U ε T)
    {t : ℝ} (ht : t ∈ Icc ε T) :
    smoothToLp g (h.slice ht) = mildSolution g u₀ f t := by
  let c : TensorEigenIdx g 0 0 → ℝ := fun i => scalarForcedCoeff (I := I) (M := M) g u₀ f i t
  let σ : ℝ := ((Module.finrank ℝ E / 2 + 1 : ℕ) : ℝ)
  have hc_sum : Summable (fun i : TensorEigenIdx g 0 0 =>
      |c i| * (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (σ / 2)) := by
    obtain ⟨p, hp, htail_p⟩ := scalar_eigen_tail (I := I) (M := M) g
    let Mc : ℕ := Nat.ceil (σ + p)
    obtain ⟨Cm, hCm, hbm⟩ := h.bounds 0 Mc
    have hd : Summable (fun i : TensorEigenIdx g 0 0 =>
        tensorSobolevWeight (I := I) (M := M) i (Mc : ℝ) * (c i) ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun i => mul_nonneg (tensorSobolevWeight_nonneg (I := I) (M := M) i (Mc : ℝ)) (sq_nonneg _))
        ?_ hCm
      intro i
      have hb := hbm i t ht
      simpa [c, iteratedDeriv] using hb
    exact summable_abs_mul_hsWeight_of_weighted (I := I) (M := M) g c hp htail_p hd
  exact ext_scalarEigenFunctionLp g (scalarSpecCoeff_eq_inner g c (h.slice ht)
    (fun x => by rfl) hc_sum)

theorem hasDerivAt (h : ScalarForcedRegularity g u₀ f U ε T)
    {t : ℝ} (ht : t ∈ Ioo ε T) (x : M) :
    HasDerivAt (fun s => scalarForcedFlow g u₀ f s x)
      (scalarSpecSum g (fun i s => deriv (scalarForcedCoeff g u₀ f i) s) t x) t := by
  have hd := scalarSpec_d1 g (scalar_eigen_tail g) h.lt
    (fun i s => scalarForcedCoeff g u₀ f i s)
    (isOpen_duhamelDomain h.isOpen) (Icc_subset_duhamelDomain h.pos h.subset)
    (fun i => scalarForcedCoeff_contDiffOn g u₀ h.isOpen h.continuous i 1 (h.forcing i))
    (fun j _ m => h.bounds j m) x (Ioo_subset_Icc_self ht)
  exact hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Identify the derivative by reconstructing the single smooth function Δu(t) + F(t). -/
theorem hasDerivAt_laplacian_add (h : ScalarForcedRegularity g u₀ f U ε T)
    {t : ℝ} (ht : t ∈ Ioo ε T) (v : SmoothScalar g) (hv : smoothToLp g v = f t) (x : M) :
    HasDerivAt (fun s => scalarForcedFlow g u₀ f s x)
      ((h.slice (Ioo_subset_Icc_self ht)).laplacian.toFun x + v.toFun x) t := by
  have ht' := Ioo_subset_Icc_self ht
  refine (h.hasDerivAt ht x).congr_deriv ?_
  refine scalarSpecSum_eq_of_smooth g _ ((h.slice ht').laplacian + v) t ?_ x
  intro i
  have hd := scalarForcedCoeff_hasDerivAt g u₀ h.isOpen h.continuous
    (h.pos.trans ht.1) ((Icc_subset_Icc_right ht.2.le).trans h.subset) i
  rw [hd.deriv, map_add, inner_add_right, inner_scalarEigenFunctionLp_laplacian,
    h.smoothToLp_slice ht', hv]
  rfl

theorem isHeatForcedOnStationary (h : ScalarForcedRegularity g u₀ f U ε T)
    (F : ℝ → SmoothScalar g) (hfF : ∀ t ∈ Ioo ε T, smoothToLp g (F t) = f t) :
    Parabolic.IsHeatForcedOnStationary (RealTimeInterval.closed ε T h.lt.le) g
      (fun t x => (F t).toFun x) (scalarForcedFlow g u₀ f) := by
  refine ⟨h.smooth.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl), h.smooth.continuousOn,
    fun _ ht => (h.slice ht).smooth, ?_⟩
  intro t ht x
  refine (h.hasDerivAt_laplacian_add ht (F t) (hfF t ht) x).congr_deriv ?_
  let u := h.slice (Ioo_subset_Icc_self ht)
  change u.laplacian.toFun x + _ = laplacian (LeviCivita g) g u.toFun x + _
  rw [laplacian_levi_eq g u.smooth x, SmoothScalar.laplacian_toFun]

theorem of_jointSmoothForcing
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) (hIcc : Set.Icc (0 : ℝ) T ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ)) :
    ScalarForcedRegularity g u₀ (fun t => smoothToLp g (F t)) U ε T := by
  set f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
    fun t => smoothToLp (I := I) (M := M) g (F t)
  have hfF : ∀ t : ℝ, t ∈ U → smoothToLp (I := I) (M := M) g (F t) = f t := by
    intro t ht
    rfl
  have hf : ContinuousOn f U := by
    have hcont := smoothToLp_timeDerivField_continuousOn (I := I) (M := M) g F hU hF 0
    refine hcont.congr ?_
    intro t ht
    calc
      f t = smoothToLp (I := I) (M := M) g (F t) := rfl
      _ = smoothToLp (I := I) (M := M) g (scalarTimeDerivField g F hU hF 0 t) := by
            rw [scalarTimeDerivField_zero (I := I) (M := M) g F hU hF ht]
  exact ⟨hU, hf, hε, hεT, hIcc, forcingCoeff_contDiffOn_of_jointSmoothForcing g F hU hF hfF,
    forcedFlow_hderiv_of_jointSmoothForcing g u₀ F hU hF hf hfF hε hεT hIcc⟩

end ScalarForcedRegularity

theorem scalarForcedFlow_isHeatForcedOnStationary_of_weightedCoeffBounds
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    {f : ℝ → Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)}
    (hf : ContDiff ℝ ∞ f)
    (F : ℝ → SmoothScalar g)
    (hfF : ∀ t : ℝ, smoothToLp (I := I) (M := M) g (F t) = f t)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T)
    (hderiv : ∀ j m : ℕ, ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
      ∀ i t, t ∈ Set.Icc ε T →
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          (iteratedDeriv j (fun s : ℝ => scalarForcedCoeff (I := I) (M := M) g u₀ f i s) t) ^ 2 ≤ Cm i) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatForcedOnStationary
      (RealTimeInterval.closed ε T hεT.le) g
      (fun t x => (F t).toFun x) (scalarForcedFlow g u₀ f) := by
  have h : ScalarForcedRegularity g u₀ f univ ε T := by
    refine ⟨isOpen_univ, hf.continuous.continuousOn, hε, hεT, subset_univ _, ?_, hderiv⟩
    intro i n
    exact (scalarForcingCoeff_contDiff g (hf.of_le (by simp)) i).contDiffOn
  exact h.isHeatForcedOnStationary F (fun t _ => hfF t)

theorem scalarForcedFlow_isHeatForcedOnStationary_of_jointSmoothForcing
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) (hIcc : Set.Icc (0 : ℝ) T ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ)) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatForcedOnStationary
      (RealTimeInterval.closed ε T hεT.le) g
      (fun t x => (F t).toFun x)
      (scalarForcedFlow g u₀ (fun t => smoothToLp (I := I) (M := M) g (F t))) := by
  exact (ScalarForcedRegularity.of_jointSmoothForcing g u₀ F hU hε hεT hIcc hF).isHeatForcedOnStationary
    F (fun _ _ => rfl)

theorem scalarForcedFlow_slice_toL2_eq_mildSolution_of_jointSmoothForcing
    (g : SmoothRiemannianMetric I M)
    (u₀ : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g))
    (F : ℝ → SmoothScalar g)
    {U : Set ℝ} (hU : IsOpen U)
    {ε T : ℝ} (hε : 0 < ε) (hεT : ε < T) (hIcc : Set.Icc (0 : ℝ) T ⊆ U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => (F q.1).toFun q.2) (U ×ˢ Set.univ))
    {t : ℝ} (ht : t ∈ Set.Icc ε T) :
    ∃ slice : SmoothScalar g,
      (∀ x : M, slice.toFun x = scalarForcedFlow g u₀
        (fun s => smoothToLp (I := I) (M := M) g (F s)) t x) ∧
      smoothToLp (I := I) (M := M) g slice = mildSolution (I := I) (M := M) g u₀
        (fun s => smoothToLp (I := I) (M := M) g (F s)) t := by
  have h := ScalarForcedRegularity.of_jointSmoothForcing g u₀ F hU hε hεT hIcc hF
  exact ⟨h.slice ht, fun _ => rfl, h.smoothToLp_slice ht⟩

private lemma summable_tensorSobolevWeight_mul_coeff_sq_of_smooth
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g) (σ : ℝ) :
    Summable (fun i : TensorEigenIdx g 0 0 =>
      tensorSobolevWeight (I := I) (M := M) i σ *
        (tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
          (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i) ^ 2) := by
  classical
  let S : SmoothCcTensor g 0 0 := scalarCcLift g u₀
  let V : TensorHs (I := I) (M := M) g 0 0 σ :=
    ccTensorToHs (I := I) (M := M) g 0 σ S
  have hcoeff (i : TensorEigenIdx g 0 0) : (V.coeff i) =
      tensorL2Coeff (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
        (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i := by
    dsimp [V, S]
  exact Summable.congr V.weighted_summable (fun i => by
    rw [hcoeff i])

theorem scalarHeatFlowTensor_smoothInitial_contMDiffOn_closed
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} (hT : 0 < T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M =>
        scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) q.1 q.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  classical
  rw [contMDiffOn_infty]
  intro N
  have hU : Set.Icc 0 T ⊆ Set.univ := Set.subset_univ _
  have hc (i : TensorEigenIdx g 0 0) :
      ContDiffOn ℝ (N : ℕ)
        (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g
          (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s) Set.univ := by
    exact (scalarHeatCoeff_contDiff (I := I) (M := M) g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i (N : ℕ∞)).contDiffOn
  set hc' := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0
  let d : TensorEigenIdx g 0 0 → ℝ := fun i =>
    tensorL2Coeff (I := I) (M := M) hc' (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i
  have hmass : ∀ j : ℕ, j ≤ N → ∀ m : ℕ,
      ∃ Cm : TensorEigenIdx g 0 0 → ℝ, Summable Cm ∧
        ∀ i t, t ∈ Set.Icc 0 T →
          tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g
              (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s) t) ^ 2 ≤ Cm i := by
    intro j hj m
    have hdecay := summable_tensorSobolevWeight_mul_coeff_sq_of_smooth
      (I := I) (M := M) g u₀ ((m : ℝ) + (2 * (j + 1) : ℕ))
    refine ⟨fun i => tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + (2 * (j + 1) : ℕ)) *
        (d i) ^ 2, ?_, ?_⟩
    · exact Summable.congr hdecay (fun i => by
        dsimp [d])
    · intro i t ht
      have ht0 : 0 ≤ t := (Set.mem_Icc.mp ht).1
      have hlam0 : 0 ≤ TensorEigenIdx.lambda (I := I) (M := M) i :=
        tensor_lambda_nonneg (I := I) (M := M) i
      have hder := scalarHeatCoeff_iteratedDeriv (I := I) (M := M) g
        (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i t j
      have hsq : (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g
            (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s) t) ^ 2 =
          TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
            Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) * (d i) ^ 2 :=
        scalarHeatCoeff_deriv_sq (I := I) (M := M) g
          (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i t j
      have hle1 : TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
            Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) ≤
          (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * (j + 1) : ℕ) := by
        have hpow : TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) ≤
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * (j + 1) : ℕ) := by
          calc
            TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j)
                ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * j) :=
                  pow_le_pow_left₀ hlam0 (by linarith) (2 * j)
            _ ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * (j + 1) : ℕ) := by
                  exact pow_le_pow_right₀ (by linarith) (by omega)
        have hexp : Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        calc
          TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
              Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t))
              ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * (j + 1) : ℕ) *
                  Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) := by
                exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
          _ ≤ (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * (j + 1) : ℕ) := by
                rw [mul_comm]
                exact mul_le_of_le_one_left (by positivity) hexp
      have hw : tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * (j + 1) : ℕ) =
          tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + (2 * (j + 1) : ℕ)) := by
        unfold tensorSobolevWeight
        rw [← Real.rpow_natCast (1 + TensorEigenIdx.lambda (I := I) (M := M) i)
          (2 * (j + 1) : ℕ)]
        rw [← Real.rpow_add (by linarith [hlam0] : 0 < 1 + TensorEigenIdx.lambda (I := I) (M := M) i)]
      calc
        tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            (iteratedDeriv j (fun s : ℝ => scalarHeatCoeff (I := I) (M := M) g
              (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s) t) ^ 2
            = tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
                (TensorEigenIdx.lambda (I := I) (M := M) i ^ (2 * j) *
                  Real.exp (-(2 * TensorEigenIdx.lambda (I := I) (M := M) i * t)) * (d i) ^ 2) := by
              rw [hsq]
        _ ≤ tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
              ((1 + TensorEigenIdx.lambda (I := I) (M := M) i) ^ (2 * (j + 1) : ℕ) * (d i) ^ 2) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hle1 (sq_nonneg _))
                (tensorSobolevWeight_nonneg (I := I) (M := M) i (m : ℝ))
        _ = tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + (2 * (j + 1) : ℕ)) * (d i) ^ 2 := by
              rw [← mul_assoc]
              rw [hw]
  rw [show (fun q : ℝ × M ↦ scalarHeatFlowTensor g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) q.1 q.2) =
    (fun q : ℝ × M ↦ scalarSpecSum (I := I) (M := M) g
      (fun i s ↦ scalarHeatCoeff (I := I) (M := M) g
        (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s) q.1 q.2) by rfl]
  exact scalar_path_recon (I := I) (M := M) g htail hT N
    (fun i s => scalarHeatCoeff (I := I) (M := M) g
      (SmoothCcTensor.toL2 (scalarCcLift g u₀)) i s)
    (U := Set.univ) isOpen_univ hU hc hmass

theorem scalarHeatFlowTensor_smoothInitial_strict_pos
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} (hT : 0 ≤ T)
    (hpos0 : ∀ x : M, 0 < u₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      0 < scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t x := by
  classical
  have hmin : ∃ c : ℝ, 0 < c ∧ ∀ x : M, c ≤ u₀.toFun x := by
    have hcont : Continuous u₀.toFun := u₀.smooth.continuous
    by_cases hM : Nonempty M
    · let x₀ : M := Classical.choice hM
      have hmin' : ∃ x : M, ∀ y : M, u₀.toFun x ≤ u₀.toFun y := by
        refine hcont.exists_forall_le' x₀ ?_
        simp [Filter.cocompact_eq_bot]
      let xm : M := Classical.choose hmin'
      exact ⟨u₀.toFun xm, hpos0 xm, Classical.choose_spec hmin'⟩
    · have : IsEmpty M := not_nonempty_iff.mp hM
      exact ⟨(1 : ℝ), zero_lt_one, fun x => (IsEmpty.false x).elim⟩
  obtain ⟨c₀, hc₀, hc₀_le⟩ := hmin
  have hconst : DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed 0 T hT) g (fun _ _ => c₀) := by
    change DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn
      (RealTimeInterval.closed 0 T hT) (stationaryMetricFamily g)
      (fun _ _ => (0 : ℝ)) (fun _ _ => c₀)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact contMDiffOn_const
    · exact continuousOn_const
    · intro t ht
      exact contMDiff_const
    · intro t ht x
      have hd : HasDerivAt (fun s : ℝ => c₀) (0 : ℝ) t :=
        hasDerivAt_const (c := c₀) (x := t)
      refine hd.congr_deriv ?_
      have hlap : laplacianAt (I := I) (stationaryMetricFamily g) t
          (fun _ : M => c₀) x = 0 := by
        unfold laplacianAt stationaryMetricFamily
        exact laplacian_const (I := I) (LeviCivita (I := I) g) g c₀ x
      rw [hlap]
      simp
  have hcomp := DifferentialGeometry.Analysis.Parabolic.heat_comparison
    (I := I) (stationaryMetricFamily g) hT (fun _ _ => c₀)
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)))
    hconst (scalarHeatFlowTensor_isHeatOnStationary_smoothInitial (I := I) (M := M) g u₀ htail hT)
    (fun x => by
      rw [scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x]
      exact hc₀_le x)
  intro t ht x
  exact lt_of_lt_of_le hc₀ (hcomp t ht x)

theorem scalarHeatFlowTensor_smoothInitial_strict_pos_of_nonzero
    [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    {T : ℝ} (hT : 0 ≤ T)
    (hpos0 : ∀ x : M, 0 ≤ u₀.toFun x)
    {c : M} (hc : 0 < u₀.toFun c)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (y : M) :
    0 < scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) t y := by
  classical
  have hu := scalarHeatFlowTensor_isHeatOnStationary_smoothInitial
    (I := I) (M := M) g u₀ htail hT
  have ht0 : 0 < t := (Set.mem_Ioo.mp ht).1
  let D : RealTimeInterval := RealTimeInterval.closed (-1) (t + 1) (by linarith : -1 ≤ t + 1)
  have hG : MetricFamilySmoothOn (I := I) (M := M) D (stationaryMetricFamily g).metric :=
    metricFamilySmoothOn_stationary (I := I) (M := M) g D
  have hslab : Set.Icc 0 t ⊆ D.regular := by
    intro s hs
    dsimp [D]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hconn : ∀ s ∈ Set.Icc 0 t,
      (stationaryMetricFamily g).connection s = LeviCivita (I := I)
        ((stationaryMetricFamily g).metric s) := by
    intro s hs
    rfl
  exact DifferentialGeometry.Analysis.Parabolic.heat_pos_of_initial_pos_of_metricFamilySmoothOn
    (I := I) (stationaryMetricFamily g) hT
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)))
    hu
    (fun x => by
      rw [scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x]
      exact hpos0 x)
    (by
      rw [scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ c]
      exact hc)
    ht hG hslab hconn y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem scalarHeatFlowTensor_smoothInitial_one_point_harnack_of_nonnegative_ricci
    [CompactSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    (hRic : ∀ x v, 0 ≤ ricciTensor (I := I) g x v v)
    (hpos0 : ∀ x : M, 0 < u₀.toFun x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : M) :
    scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) a x ≤
      (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) b x := by
  classical
  have hb0 : 0 ≤ b := le_trans ha.le hab
  have hbpos : 0 < b := lt_of_lt_of_le ha hab
  have hb1 : 0 ≤ b + 1 := by linarith
  have hb1pos : 0 < b + 1 := by linarith
  have hu := scalarHeatFlowTensor_isHeatOnStationary_smoothInitial
    (I := I) (M := M) g u₀ htail hb1
  have huClosed := scalarHeatFlowTensor_smoothInitial_contMDiffOn_closed
    (I := I) (M := M) g u₀ htail hb1pos
  have hpos := scalarHeatFlowTensor_smoothInitial_strict_pos
    (I := I) (M := M) g u₀ htail hb1 hpos0
  exact DifferentialGeometry.Analysis.Parabolic.Harnack.heat_solution_one_point_harnack_of_nonnegative_ricci_on
    (I := I) (M := M) g hRic (RealTimeInterval.closed 0 (b + 1) hb1)
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)))
    hu huClosed hpos ha hab
    (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)
    (fun t ht => ⟨ht.1, le_trans ht.2 (by linarith)⟩)
    (fun t ht => ⟨ht.1, lt_trans ht.2 (by linarith)⟩) x

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private theorem scalarHeatFlowTensor_smoothInitial_harnack_of_nonnegative_ricci
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (htail : EigenvalueTailSummable g 0 0)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (hRic : ∀ x v, 0 ≤ ricciTensor (I := I) g x v v)
    (hpos0 : ∀ x : M, 0 < u₀.toFun x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x y : M) :
    scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) a x ≤
      (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp ((riemannianEDist I x y).toReal ^ 2 / (4 * (b - a))) *
        scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)) b y := by
  classical
  have hb1 : 0 ≤ b + 1 := by linarith
  have hb1pos : 0 < b + 1 := by linarith
  have hu := scalarHeatFlowTensor_isHeatOnStationary_smoothInitial
    (I := I) (M := M) g u₀ htail hb1
  have huClosed := scalarHeatFlowTensor_smoothInitial_contMDiffOn_closed
    (I := I) (M := M) g u₀ htail hb1pos
  have hpos := scalarHeatFlowTensor_smoothInitial_strict_pos
    (I := I) (M := M) g u₀ htail hb1 hpos0
  exact DifferentialGeometry.Analysis.Parabolic.Harnack.heat_solution_harnack_of_nonnegative_ricci_on
    (I := I) (M := M) g hEnorm hRic (RealTimeInterval.closed 0 (b + 1) hb1)
    (scalarHeatFlowTensor g (SmoothCcTensor.toL2 (scalarCcLift g u₀)))
    hu huClosed hpos ha hab
    (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)
    (fun t ht => ⟨ht.1, le_trans ht.2 (by linarith)⟩)
    (fun t ht => ⟨ht.1, lt_trans ht.2 (by linarith)⟩) x y

private noncomputable def scalarConst
    (g : SmoothRiemannianMetric I M) (δ : ℝ) : SmoothScalar g :=
  ⟨fun _ => δ, contMDiff_const⟩

theorem scalarHeatFlow_smoothInitial_zero_apply
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g) (x : M) :
    scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) 0 x = u₀.toFun x := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  change scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
      (smoothToLp (I := I) (M := M) g u₀)) 0 x = u₀.toFun x
  rw [hU]
  exact scalarHeatFlowTensor_zero_apply (I := I) (M := M) g u₀ x

theorem scalarHeatFlow_isHeatOnStationary_smoothInitial
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 ≤ T) :
    DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed 0 T hT) g
      (scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀)) := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  change DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
    (RealTimeInterval.closed 0 T hT) g
    (scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
      (smoothToLp (I := I) (M := M) g u₀)))
  rw [hU]
  exact scalarHeatFlowTensor_isHeatOnStationary_smoothInitial
    (I := I) (M := M) g u₀ (scalar_eigen_tail (I := I) (M := M) g) hT

theorem scalarHeatFlow_smoothInitial_slice_contMDiff
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M =>
      scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    have hf : (fun x : M =>
        scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) 0 x) =
        u₀.toFun := by
      funext x
      exact scalarHeatFlow_smoothInitial_zero_apply (I := I) (M := M) g u₀ x
    rw [hf]
    exact u₀.smooth
  · have htpos : 0 < t := lt_of_le_of_ne (Set.mem_Icc.mp ht).1 (Ne.symm ht0)
    have hε : 0 < t / 2 := half_pos htpos
    have hεT : t / 2 < T := lt_of_lt_of_le (half_lt_self htpos) (Set.mem_Icc.mp ht).2
    have ht' : t ∈ Set.Icc (t / 2) T :=
      Set.mem_Icc.mpr ⟨(half_lt_self htpos).le, (Set.mem_Icc.mp ht).2⟩
    exact scalarHeatFlow_slice_contMDiff (I := I) (M := M) g
      (smoothToLp (I := I) (M := M) g u₀) hεT hε ht'

noncomputable def scalarHeatFlowSmoothInitialSlice
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) : SmoothScalar g :=
  ⟨fun x => scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x,
    scalarHeatFlow_smoothInitial_slice_contMDiff (I := I) (M := M) g u₀ ht⟩

theorem scalarHeatFlowSmoothInitialSlice_toL2_eq_heatSemigroup
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    smoothToLp (I := I) (M := M) g (scalarHeatFlowSmoothInitialSlice g u₀ ht) =
      heatSemigroup (I := I) (M := M) g t (smoothToLp (I := I) (M := M) g u₀) := by
  classical
  by_cases ht0 : t = 0
  · subst ht0
    rw [show heatSemigroup (I := I) (M := M) g 0 (smoothToLp (I := I) (M := M) g u₀) =
        smoothToLp (I := I) (M := M) g u₀ by simp]
    exact congrArg (smoothToLp (I := I) (M := M) g) (by
      apply SmoothScalar.ext
      funext x
      dsimp [scalarHeatFlowSmoothInitialSlice]
      exact scalarHeatFlow_smoothInitial_zero_apply (I := I) (M := M) g u₀ x)
  · have htpos : 0 < t := lt_of_le_of_ne (Set.mem_Icc.mp ht).1 (Ne.symm ht0)
    have hε : 0 < t / 2 := half_pos htpos
    have hεT : t / 2 < T := lt_of_lt_of_le (half_lt_self htpos) (Set.mem_Icc.mp ht).2
    have ht' : t ∈ Set.Icc (t / 2) T :=
      Set.mem_Icc.mpr ⟨(half_lt_self htpos).le, (Set.mem_Icc.mp ht).2⟩
    have hslice := scalarHeatFlowSlice_toL2_eq_heatSemigroup (I := I) (M := M) g
      (smoothToLp (I := I) (M := M) g u₀) hεT hε ht'
    have hsame : scalarHeatFlowSmoothInitialSlice g u₀ ht =
        scalarHeatFlowSlice g (smoothToLp (I := I) (M := M) g u₀) hεT hε ht' := by
      apply SmoothScalar.ext
      rfl
    rw [hsame]
    exact hslice

theorem scalarHeatFlow_smoothInitial_restrict_eq
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T ε : ℝ} (hε0 : 0 < ε) (hεT : ε < T)
    {t : ℝ} (ht : t ∈ Set.Icc ε T) :
    scalarHeatFlowSmoothInitialSlice g u₀
        (Set.mem_Icc.mpr ⟨le_trans hε0.le (Set.mem_Icc.mp ht).1, (Set.mem_Icc.mp ht).2⟩) =
      scalarHeatFlowSlice g (smoothToLp (I := I) (M := M) g u₀) hεT hε0 ht := by
  apply SmoothScalar.ext
  rfl

theorem scalarHeatFlow_smoothInitial_unique
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 ≤ T)
    (v : ℝ → M → ℝ)
    (hv : DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary
      (RealTimeInterval.closed 0 T hT) g v)
    (hinit : ∀ x : M, v 0 x = u₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      v t x = scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x := by
  have h := scalarHeatFlowTensor_smoothInitial_unique (I := I) (M := M) g u₀
    (scalar_eigen_tail (I := I) (M := M) g) hT v hv hinit
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  intro t ht x
  change v t x = scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
      (smoothToLp (I := I) (M := M) g u₀)) t x
  rw [hU]
  exact h t ht x

theorem scalarHeatFlow_smoothInitial_comparison
    (g : SmoothRiemannianMetric I M) (u₀ v₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 ≤ T)
    (hinit : ∀ x : M, u₀.toFun x ≤ v₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x ≤
        scalarHeatFlow g (smoothToLp (I := I) (M := M) g v₀) t x := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  have hV := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g v₀
  change ∀ t ∈ Set.Icc 0 T, ∀ x : M,
    scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
        (smoothToLp (I := I) (M := M) g u₀)) t x ≤
      scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
        (smoothToLp (I := I) (M := M) g v₀)) t x
  rw [hU, hV]
  exact scalarHeatFlowTensor_smoothInitial_comparison
    (I := I) (M := M) g u₀ v₀ (scalar_eigen_tail (I := I) (M := M) g) hT hinit

theorem scalarHeatFlow_smoothInitial_nonneg
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 ≤ T)
    (hinit : ∀ x : M, 0 ≤ u₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      0 ≤ scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  change ∀ t ∈ Set.Icc 0 T, ∀ x : M,
    0 ≤ scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
        (smoothToLp (I := I) (M := M) g u₀)) t x
  rw [hU]
  exact scalarHeatFlowTensor_smoothInitial_nonneg
    (I := I) (M := M) g u₀ (scalar_eigen_tail (I := I) (M := M) g) hT hinit

theorem scalarHeatFlow_smoothInitial_mass_invariant
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x, scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, u₀.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  change (∫ x, scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
        (smoothToLp (I := I) (M := M) g u₀)) t x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      ∫ x, u₀.toFun x ∂(riemannianVolumeMeasure (I := I) (M := M) g)
  rw [hU]
  exact scalarHeatFlowTensor_smoothInitial_mass_invariant
    (I := I) (M := M) g u₀ (scalar_eigen_tail (I := I) (M := M) g) ht

theorem scalarHeatFlow_smoothInitial_contMDiffOn_closed
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 < T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) q.1 q.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  change ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
    (fun q : ℝ × M => scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
      (smoothToLp (I := I) (M := M) g u₀)) q.1 q.2)
    (Set.Icc 0 T ×ˢ Set.univ)
  rw [hU]
  exact scalarHeatFlowTensor_smoothInitial_contMDiffOn_closed
    (I := I) (M := M) g u₀ (scalar_eigen_tail (I := I) (M := M) g) hT

theorem scalarHeatFlow_smoothInitial_strict_pos
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 ≤ T)
    (hpos0 : ∀ x : M, 0 < u₀.toFun x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      0 < scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  change ∀ t ∈ Set.Icc 0 T, ∀ x : M,
    0 < scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
        (smoothToLp (I := I) (M := M) g u₀)) t x
  rw [hU]
  exact scalarHeatFlowTensor_smoothInitial_strict_pos
    (I := I) (M := M) g u₀ (scalar_eigen_tail (I := I) (M := M) g) hT hpos0

theorem scalarHeatFlow_smoothInitial_strict_pos_of_nonzero
    [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 ≤ T)
    (hpos0 : ∀ x : M, 0 ≤ u₀.toFun x)
    {c : M} (hc : 0 < u₀.toFun c)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) (y : M) :
    0 < scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t y := by
  have hU := tensor00ScalarL2Equiv_symm_smoothToLp (I := I) (M := M) g u₀
  change 0 < scalarHeatFlowTensor g ((tensor00ScalarL2Equiv g).symm
      (smoothToLp (I := I) (M := M) g u₀)) t y
  rw [hU]
  exact scalarHeatFlowTensor_smoothInitial_strict_pos_of_nonzero
    (I := I) (M := M) g u₀ (scalar_eigen_tail (I := I) (M := M) g) hT hpos0 hc ht y

theorem scalarHeatFlow_smoothInitial_shift_const
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    {T : ℝ} (hT : 0 ≤ T) (δ : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : M) :
    scalarHeatFlow g (smoothToLp (I := I) (M := M) g (u₀ + scalarConst g δ)) t x =
      scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) t x + δ := by
  classical
  let D : RealTimeInterval := RealTimeInterval.closed 0 T hT
  let u : ℝ → M → ℝ := scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀)
  let v : ℝ → M → ℝ := fun s y => u s y + δ
  have hu : DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary D g u := by
    simpa [u, D] using scalarHeatFlow_isHeatOnStationary_smoothInitial
      (I := I) (M := M) g u₀ hT
  have hv : DifferentialGeometry.Analysis.Parabolic.IsHeatOnStationary D g v := by
    change DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn D (stationaryMetricFamily g)
      (fun _ _ => (0 : ℝ)) v
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hjoint := hu.jointSmooth
      have hadd := hjoint.add
        (contMDiffOn_const : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
          (fun _ : ℝ × M => δ) (D.regular ×ˢ Set.univ))
      rw [show v = fun s y ↦ u s y + δ by rfl]
      rw [show (fun q : ℝ × M ↦ u q.1 q.2 + δ) =
        (fun q : ℝ × M ↦ u q.1 q.2) + (fun _ : ℝ × M ↦ δ) by rfl]
      exact hadd
    · have hcont := hu.jointCont
      have hadd := hcont.add
        (continuousOn_const : ContinuousOn (fun _ : ℝ × M => δ) (D.carrier ×ˢ Set.univ))
      rw [show v = fun s y ↦ u s y + δ by rfl]
      rw [show (fun q : ℝ × M ↦ u q.1 q.2 + δ) =
        (fun q : ℝ × M ↦ u q.1 q.2) + (fun _ : ℝ × M ↦ δ) by rfl]
      exact hadd
    · intro s hs
      have hslicem := hu.sliceSmooth s hs
      exact hslicem.add (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => δ))
    · intro s hs x
      have hder := (hu.equation s hs x).add (hasDerivAt_const (c := δ) (x := s))
      refine hder.congr_deriv ?_
      have hlap : laplacianAt (I := I) (stationaryMetricFamily g) s
          (fun y : M => u s y + δ) x = laplacianAt (I := I) (stationaryMetricFamily g) s (u s) x := by
        have hsub := heatOperatorWithDrift_sub_const (I := I)
          (G := stationaryMetricFamily g) s (fun y : M => (0 : TangentSpace I y))
          (f := u s) (-δ)
          (fun y => (hu.sliceSmooth s (D.regular_subset hs)).mdifferentiable (by simp) y) x
        have hfun : (fun y : M => u s y - (-δ)) = fun y : M => u s y + δ := by
          funext y
          ring
        rw [hfun] at hsub
        simpa [heatOperatorWithDrift, driftTerm_zero_drift] using hsub
      change laplacianAt (I := I) (stationaryMetricFamily g) s (u s) x + 0 * u s x + 0 =
        laplacianAt (I := I) (stationaryMetricFamily g) s (fun y : M => u s y + δ) x +
          0 * (u s x + δ)
      rw [hlap]
      simp [zero_mul, add_zero]
  have hinit : ∀ y : M, v 0 y = (u₀ + scalarConst g δ).toFun y := by
    intro y
    change scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) 0 y + δ =
      (u₀ + scalarConst g δ).toFun y
    rw [scalarHeatFlow_smoothInitial_zero_apply (I := I) (M := M) g u₀ y]
    simp [scalarConst]
  have heq := scalarHeatFlow_smoothInitial_unique (I := I) (M := M) g
    (u₀ + scalarConst g δ) hT v hv hinit
  have hmain := heq t ht x
  simpa [v, u] using hmain.symm

private lemma le_of_forall_pos_lt_add
    {u v : ℝ} {C : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → u + δ ≤ C * (v + δ)) :
    u ≤ C * v := by
  by_contra hnot
  have hpos : 0 < u - C * v := sub_pos.mpr (not_le.mp hnot)
  rcases le_or_gt C 1 with hC1 | hC1
  · have hle := h (u - C * v) hpos
    nlinarith
  · have hc1' : 0 < C - 1 := sub_pos.mpr hC1
    let δ : ℝ := (u - C * v) / (2 * (C - 1))
    have hδ0 : 0 < δ := by
      dsimp [δ]
      exact div_pos hpos (mul_pos (by norm_num) hc1')
    have hle := h δ hδ0
    have hd : u - C * v ≤ (C - 1) * δ := by
      nlinarith only [hle]
    have hδeq : (C - 1) * δ = (u - C * v) / 2 := by
      dsimp [δ]
      field_simp [hc1'.ne']
    have hd' : u - C * v ≤ (u - C * v) / 2 := by
      rw [hδeq] at hd
      exact hd
    nlinarith

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
private lemma riemannianEDist_congr_enorm
    (x y : M)
    (A B : ∀ x : M, ENorm (TangentSpace I x))
    (h : ∀ (x : M) (v : TangentSpace I x),
      @enorm (TangentSpace I x) (A x) v = @enorm (TangentSpace I x) (B x) v) :
    @riemannianEDist E _ _ H _ I M _ _ A x y =
      @riemannianEDist E _ _ H _ I M _ _ B x y := by
  rw [riemannianEDist_def, riemannianEDist_def]
  apply iInf_congr
  intro γ
  apply iInf_congr
  intro hγ
  apply lintegral_congr
  intro s
  exact h (γ s) (mfderiv% γ s 1)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [CompactSpace M] in
private lemma scalarHeatFlow_smoothInitial_harnack_of_nonnegative_ricci_of_enorm
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [PseudoEMetricSpace M] [CompleteSpace M]
    [NeZero (Module.finrank ℝ E)]
    (hENorm : ∀ x : M, ENorm (TangentSpace I x))
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      @enorm (TangentSpace I x) (hENorm x) v =
        ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (hedist : ∀ (x y : M), edist x y =
      @riemannianEDist E _ _ H _ I M _ _ hENorm x y)
    (hRic : ∀ x v, 0 ≤ ricciTensor (I := I) g x v v)
    (hpos0 : ∀ x : M, 0 ≤ u₀.toFun x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x y : M) :
    scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) a x ≤
      (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp ((edist x y).toReal ^ 2 / (4 * (b - a))) *
        scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) b y := by
  classical
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let RBNAG : ∀ x : M, NormedAddCommGroup (TangentSpace I x) :=
    fun x => Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
      (E := fun x : M => TangentSpace I x) x
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) :=
    fun x => Bundle.instInnerProductSpaceReal (E := fun x : M => TangentSpace I x) x
  let : ∀ x : M, NormedSpace ℝ (TangentSpace I x) := fun x => inferInstance
  have hcrb : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := by
    refine ⟨⟨fun x => g.inner x, g.contMDiff.continuous, ?eq⟩⟩
    intro x v w
    rfl
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) := hcrb
  let RBENorm : ∀ x : M, ENorm (TangentSpace I x) := fun x =>
    (inferInstance : SeminormedAddGroup (TangentSpace I x)).toESeminormedAddMonoid.toENorm
  have hEnormRB : Geometry.Riemannian.IsMetricNorm (I := I) (M := M) g := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hnorm_eq : ∀ (x : M) (v : TangentSpace I x),
      @enorm (TangentSpace I x) (hENorm x) v =
        @enorm (TangentSpace I x) (RBENorm x) v := by
    intro x v
    exact (hEnorm x v).trans (hEnormRB x v).symm
  have : IsRiemannianManifold I M := ⟨fun x y =>
    (hedist x y).trans (riemannianEDist_congr_enorm x y hENorm RBENorm hnorm_eq)⟩
  have hdistRB : @riemannianEDist E _ _ H _ I M _ _ RBENorm x y = edist x y :=
    ((inferInstance : IsRiemannianManifold I M).out x y).symm
  have hb1 : 0 ≤ b + 1 := by linarith
  have hb1pos : 0 < b + 1 := by linarith
  let C : ℝ := (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    Real.exp ((edist x y).toReal ^ 2 / (4 * (b - a)))
  have hle_all : ∀ δ : ℝ, 0 < δ →
      scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) a x + δ ≤
        C * (scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) b y + δ) := by
    intro δ hδ
    let uδ : ℝ → M → ℝ :=
      scalarHeatFlow g (smoothToLp (I := I) (M := M) g (u₀ + scalarConst g δ))
    have hposδ0 : ∀ y : M, 0 < (u₀ + scalarConst g δ).toFun y := by
      intro y
      simp [scalarConst]
      linarith [hpos0 y, hδ]
    have huδ := scalarHeatFlow_isHeatOnStationary_smoothInitial (I := I) (M := M) g
      (u₀ + scalarConst g δ) hb1
    have huδClosed := scalarHeatFlow_smoothInitial_contMDiffOn_closed (I := I) (M := M) g
      (u₀ + scalarConst g δ) hb1pos
    have hposδ := scalarHeatFlow_smoothInitial_strict_pos (I := I) (M := M) g
      (u₀ + scalarConst g δ) hb1 hposδ0
    have hharnack := DifferentialGeometry.Analysis.Parabolic.Harnack.heat_solution_harnack_of_nonnegative_ricci_on
      (I := I) (M := M) g hEnormRB hRic (RealTimeInterval.closed 0 (b + 1) hb1) uδ
      huδ huδClosed
      (fun t ht x => hposδ t ht x)
      ha hab
      (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)
      (fun t ht => ⟨ht.1, le_trans ht.2 (by linarith)⟩)
      (fun t ht => ⟨ht.1, lt_trans ht.2 (by linarith)⟩) x y
    have hshift_a := scalarHeatFlow_smoothInitial_shift_const (I := I) (M := M) g u₀ hb1 δ
      (Set.mem_Icc.mpr ⟨le_of_lt ha, by linarith⟩) x
    have hshift_b := scalarHeatFlow_smoothInitial_shift_const (I := I) (M := M) g u₀ hb1 δ
      (Set.mem_Icc.mpr ⟨le_trans ha.le (le_of_lt hab), by linarith⟩) y
    rw [← hshift_a, ← hshift_b]
    simpa [uδ, hdistRB] using hharnack
  simpa [C] using le_of_forall_pos_lt_add hle_all

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem scalarHeatFlow_smoothInitial_one_point_harnack_of_nonnegative_ricci
    [CompactSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (hRic : ∀ x v, 0 ≤ ricciTensor (I := I) g x v v)
    (hpos0 : ∀ x : M, 0 ≤ u₀.toFun x)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (x : M) :
    scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) a x ≤
      (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) b x := by
  classical
  have hb1 : 0 ≤ b + 1 := by linarith
  have hb1pos : 0 < b + 1 := by linarith
  let C : ℝ := (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hle_all : ∀ δ : ℝ, 0 < δ →
      scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) a x + δ ≤
        C * (scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) b x + δ) := by
    intro δ hδ
    let uδ : ℝ → M → ℝ :=
      scalarHeatFlow g (smoothToLp (I := I) (M := M) g (u₀ + scalarConst g δ))
    have hposδ0 : ∀ y : M, 0 < (u₀ + scalarConst g δ).toFun y := by
      intro y
      simp [scalarConst]
      linarith [hpos0 y, hδ]
    have huδ := scalarHeatFlow_isHeatOnStationary_smoothInitial (I := I) (M := M) g
      (u₀ + scalarConst g δ) hb1
    have huδClosed := scalarHeatFlow_smoothInitial_contMDiffOn_closed (I := I) (M := M) g
      (u₀ + scalarConst g δ) hb1pos
    have hposδ := scalarHeatFlow_smoothInitial_strict_pos (I := I) (M := M) g
      (u₀ + scalarConst g δ) hb1 hposδ0
    have hharnack := DifferentialGeometry.Analysis.Parabolic.Harnack.heat_solution_one_point_harnack_of_nonnegative_ricci_on
      (I := I) (M := M) g hRic (RealTimeInterval.closed 0 (b + 1) hb1) uδ
      huδ huδClosed
      (fun t ht x => hposδ t ht x)
      ha hab
      (fun t ht => ⟨lt_of_lt_of_le ha ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩)
      (fun t ht => ⟨ht.1, le_trans ht.2 (by linarith)⟩)
      (fun t ht => ⟨ht.1, lt_trans ht.2 (by linarith)⟩) x
    have hshift_a := scalarHeatFlow_smoothInitial_shift_const (I := I) (M := M) g u₀ hb1 δ
      (Set.mem_Icc.mpr ⟨le_of_lt ha, by linarith⟩) x
    have hshift_b := scalarHeatFlow_smoothInitial_shift_const (I := I) (M := M) g u₀ hb1 δ
      (Set.mem_Icc.mpr ⟨le_trans ha.le hab, by linarith⟩) x
    rw [← hshift_a, ← hshift_b]
    simpa [uδ] using hharnack
  simpa [C] using le_of_forall_pos_lt_add hle_all

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem scalarHeatFlow_smoothInitial_harnack_of_nonnegative_ricci
    [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
    [CompactSpace M] [ConnectedSpace M]
    [VectorBundle ℝ E (TangentSpace I : M → Type _)]
    [PseudoEMetricSpace M] [CompleteSpace M]
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (u₀ : SmoothScalar g)
    (hEnorm : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)))
    (hedist : ∀ (x y : M), edist x y = riemannianEDist I x y)
    (hRic : ∀ x v, 0 ≤ ricciTensor (I := I) g x v v)
    (hpos0 : ∀ x : M, 0 ≤ u₀.toFun x)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (x y : M) :
    scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) a x ≤
      (b / a) ^ ((Module.finrank ℝ E : ℝ) / 2) *
        Real.exp ((riemannianEDist I x y).toReal ^ 2 / (4 * (b - a))) *
        scalarHeatFlow g (smoothToLp (I := I) (M := M) g u₀) b y := by
  classical
  have hedistE : ∀ (x y : M), edist x y =
      @riemannianEDist E _ _ H _ I M _ _
        (fun x : M => (inferInstance : ENorm (TangentSpace I x))) x y := by
    intro x y
    calc
      edist x y = riemannianEDist I x y := hedist x y
      _ = @riemannianEDist E _ _ H _ I M _ _
            (fun x : M => (inferInstance : ENorm (TangentSpace I x))) x y := by
        rw [riemannianEDist_def]
  have hEnormE : ∀ (x : M) (v : TangentSpace I x),
      @enorm (TangentSpace I x)
        ((fun x : M => (inferInstance : ENorm (TangentSpace I x))) x) v =
        ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    intro x v
    exact hEnorm x v
  have hmain := scalarHeatFlow_smoothInitial_harnack_of_nonnegative_ricci_of_enorm
    (I := I) (M := M) (fun x : M => (inferInstance : ENorm (TangentSpace I x)))
    g u₀ hEnormE hedistE hRic hpos0 ha hab x y
  simpa [hedist x y] using hmain

end HeatEquation
end Analysis
end DifferentialGeometry

end
