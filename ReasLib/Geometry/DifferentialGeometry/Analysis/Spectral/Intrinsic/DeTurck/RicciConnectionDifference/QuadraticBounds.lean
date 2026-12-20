/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.AdjointBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderZero.KernelJetGrid
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.FibreBounds

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq
  riemannianFiberNormSq_eq_tensorInnerPointwise riemannianFiberNormSq_nonneg
  tensorInnerPointwise tensorInnerPointwise_sq_le_mul)

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

private local instance aaTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance aaTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance aaTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance aaTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

private local instance aaTensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceQuadraticKernel_fiberNormSq_le
    (g gm : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq g 2 4 x
        ((ricciConnectionDifferenceQuadraticKernel g gm).toSection x) ≤
      36 * (Module.finrank ℝ E : ℝ) ^ 3 *
        riemannianFiberNormSq g 1 2 x
            ((connectionDifferenceSection gm g).toSection x) ^ 2 := by
  rw [mul_assoc (36 : ℝ)]
  refine riemannianFiberNormSq_iteratedCovGrad_ricciConnectionDifferenceQuadraticKernel_le
    g gm 0 x ?_
  intro W hW
  have hinner := riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContrInsertionInnerField_le
    g gm 0 x
  have houter := riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContravariantInsertionField_le
    g gm 0 x
  rw [← hW 0 x] at hinner
  simp only [iteratedCovGrad_zero, Nat.add_zero] at houter hinner ⊢
  rw [operatorFieldComposition_toSection]
  refine (riemannianFiberNormSq_compRS_le_mul g 2 3 4 x _ _).trans ?_
  refine (mul_le_mul houter hinner (riemannianFiberNormSq_nonneg g 2 3 x _)
    ((riemannianFiberNormSq_nonneg g 3 4 x _).trans houter)).trans_eq ?_
  ring

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
theorem ricciConnectionDifferenceQuadraticCoefficient_fiberNormSq_le (g : SmoothRiemannianMetric I M) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ (gm : SmoothRiemannianMetric I M) (P : SmoothCcTensor g 0 2)
        (_htie : ∀ (y : M) (u v : TangentSpace I y),
          gm.inner y u v = g.inner y u v +
            ccTensorBilinSymm (I := I) g P y u v)
        {delta : Real}, delta ≤ 1 / 2 → 0 ≤ delta →
        metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g P) delta →
        ∀ x : M,
          riemannianFiberNormSq (I := I) (M := M) g 2 2 x
              ((ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gm).toSection x) ≤
            C ^ 2 *
              riemannianFiberNormSq (I := I) (M := M) g 0 3 x
                ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x) ^ 2 := by
  classical
  obtain ⟨Ct, hCt0, htrace⟩ :=
    riemannianFiberNormSq_iteratedCovGrad_ricciCometricFourTraceCastG0_diagonalProductGrid_le
      (I := I) (M := M) g (show (1 / 2 : Real) < 1 by norm_num)
  obtain ⟨Ca, hCa0, hconn⟩ :=
    connectionDifferenceSection_riemannianFiberNormSq_le_iteratedCovGrad_of_lt_one
      (I := I) (M := M) g (δ₀ := 1 / 2)
        (show (1 / 2 : Real) < 1 by norm_num)
  let d : Real := Module.finrank Real E
  let K : Real := Ct 0 * (36 * d ^ 3 * Ca ^ 4)
  have hK0 : 0 ≤ K := by
    dsimp only [K, d]
    exact mul_nonneg (hCt0 0) (by positivity)
  refine ⟨Real.sqrt K, Real.sqrt_nonneg _, ?_⟩
  intro gm P htie delta hdelta hdelta0 hPbound x
  let instTens : Bundle.RiemannianBundle
      (fun y : M => TensorRSSpace 0 3 I y) :=
    tensorRSRiemannianBundle (I := I) (M := M) g 0 3
  let P1 : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
  let Ac : Real := riemannianFiberNormSq (I := I) (M := M) g 1 2 x
    ((connectionDifferenceSection (I := I) gm g).toSection x)
  let Kr : Real := riemannianFiberNormSq (I := I) (M := M) g 2 4 x
    ((ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm).toSection x)
  let Tr : Real := riemannianFiberNormSq (I := I) (M := M) g 4 2 x
    ((ricciCometricFourTraceCastG0 (I := I) g gm).toSection x)
  have hP10 : 0 ≤ P1 := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  have hAc0 : 0 ≤ Ac := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 1 2 x _
  have hAc : Ac ≤ Ca ^ 2 * P1 := by
    have hraw := hconn gm P hdelta hdelta0 htie hPbound x
    calc
      Ac ≤ Ca ^ 2 *
          ‖((iteratedCovGrad (I := I) g 0 2 1 P).toSection x :
            TensorRSSpace 0 3 I x)‖ ^ 2 := by
        simpa only [Ac] using hraw
      _ = Ca ^ 2 * P1 := by
        have hn := riemannianFiberNormSq_eq_bundle_norm_sq
          (I := I) (M := M) g 0 3 x
          ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
        exact congrArg (fun z : Real => Ca ^ 2 * z) hn.symm
  have hAcSq : Ac ^ 2 ≤ (Ca ^ 2 * P1) ^ 2 := by
    nlinarith [sq_nonneg Ac, sq_nonneg (Ca ^ 2 * P1)]
  have hKr : Kr ≤ 36 * d ^ 3 * Ac ^ 2 := by
    simpa only [Kr, Ac, d, mul_assoc] using
      ricciConnectionDifferenceQuadraticKernel_fiberNormSq_le (I := I) (M := M) g gm x
  have hTr : Tr ≤ Ct 0 := by
    have hraw := htrace gm P htie hdelta hdelta0 hPbound 0 x
    simpa only [Tr, iteratedCovGrad_zero, Nat.zero_add, Nat.add_zero,
      Finset.sum_range_one, Combinatorics.antidiagonalTupleGrid_zero,
      mul_one] using hraw
  have hcomp := riemannianFiberNormSq_compRS_le_mul
    (I := I) (M := M) g 2 4 2 x
    ((ricciCometricFourTraceCastG0 (I := I) g gm).toSection x)
    ((ricciConnectionDifferenceQuadraticKernel (I := I) (M := M) g gm).toSection x)
  rw [ricciConnectionDifferenceQuadraticTerm, operatorFieldComposition_toSection]
  calc
    _ ≤ Tr * Kr := by simpa only [Tr, Kr] using hcomp
    _ ≤ Tr * (36 * d ^ 3 * Ac ^ 2) :=
      mul_le_mul_of_nonneg_left hKr
        (riemannianFiberNormSq_nonneg (I := I) (M := M) g 4 2 x _)
    _ ≤ (Ct 0) * (36 * d ^ 3 * Ac ^ 2) := by
      exact mul_le_mul_of_nonneg_right hTr
        (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (sq_nonneg Ac))
    _ ≤ (Ct 0) * (36 * d ^ 3 * (Ca ^ 2 * P1) ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hAcSq
          (mul_nonneg (by norm_num) (by positivity))) (hCt0 0)
    _ = K * P1 ^ 2 := by
      simp only [K]
      ring
    _ = (Real.sqrt K) ^ 2 * P1 ^ 2 := by rw [Real.sq_sqrt hK0]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem aa_pair_point
    (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 2) (F : SmoothCcTensor g 2 2)
    {C delta : Real} (hC0 : 0 ≤ C)
    (hW : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 2 x
          (W.toSection x) ≤
        (Module.finrank Real E : Real) ^ 2 * delta ^ 2)
    (hF : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) ≤
        C ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            ((iteratedCovGrad (I := I) g 0 2 1 W).toSection x) ^ 2)
    (x : M) :
    |tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (W.toFun x)
        ((operatorFieldApply (I := I) (M := M) g 2 2 F W).toFun x)| ≤
      (Module.finrank Real E : Real) ^ 2 * C * delta ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          ((iteratedCovGrad (I := I) g 0 2 1 W).toSection x) := by
  classical
  let S := W.toSection x
  let U := (operatorFieldApply (I := I) (M := M) g 2 2 F W).toSection x
  let d : Real := Module.finrank Real E
  let p : Real := riemannianFiberNormSq (I := I) (M := M) g 0 2 x S
  let q : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
    ((iteratedCovGrad (I := I) g 0 2 1 W).toSection x)
  let B : Real := d ^ 2 * delta ^ 2
  let R : Real := C ^ 2 * q ^ 2
  have hp0 : 0 ≤ p := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 2 x S
  have hq0 : 0 ≤ q := riemannianFiberNormSq_nonneg
    (I := I) (M := M) g 0 3 x _
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hp : p ≤ B := by simpa only [p, B, S, d] using hW x
  have hU : riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤ R * p := by
    have happ : riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤
        riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) * p := by
      dsimp only [U, p]
      rw [operatorFieldApplication_toSection]
      exact riemannianFiberNormSq_compRS_le_mul g 0 2 2 x _ _
    calc
      _ ≤ riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) * p := happ
      _ ≤ (C ^ 2 * q ^ 2) * p :=
        mul_le_mul_of_nonneg_right (by simpa only [q] using hF x) hp0
      _ = R * p := by rfl
  have hcs := tensorInnerPointwise_sq_le_mul
    (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)
  have hcs' :
      (tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)) ^ 2 ≤
          p * riemannianFiberNormSq (I := I) (M := M) g 0 2 x U := by
    simpa only [p, riemannianFiberNormSq_eq_tensorInnerPointwise] using hcs
  have hprod : p * riemannianFiberNormSq (I := I) (M := M) g 0 2 x U ≤
      (d ^ 2 * C * delta ^ 2 * q) ^ 2 := by
    calc
      _ ≤ p * (R * p) := mul_le_mul_of_nonneg_left hU hp0
      _ ≤ B * (R * B) :=
        mul_le_mul hp (mul_le_mul_of_nonneg_left hp hR0)
          (mul_nonneg hR0 hp0) hB0
      _ = (d ^ 2 * C * delta ^ 2 * q) ^ 2 := by
        simp only [B, R]
        ring
  have hsq := hcs'.trans hprod
  have hrhs0 : 0 ≤ d ^ 2 * C * delta ^ 2 * q := by positivity
  change |tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)| ≤
    d ^ 2 * C * delta ^ 2 * q
  nlinarith [sq_abs (tensorInnerPointwise (I := I) (M := M) g 0 2 x
    (TensorRSSpace.toModel S) (TensorRSSpace.toModel U)),
    abs_nonneg (tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (TensorRSSpace.toModel S) (TensorRSSpace.toModel U))]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma aa_bound_mono
    (g : SmoothRiemannianMetric I M) (W : SmoothCcTensor g 0 2)
    {a b : Real} (hab : a ≤ b)
    (ha : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) a) :
    metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g W) b := by
  intro x u v
  exact (ha x u v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

theorem ricciConnectionDifferenceQuadratic_path_pairing_le (g : SmoothRiemannianMetric I M)
    {eta : Real} (heta : 0 < eta) :
    ∃ delta0 : Real, 0 < delta0 ∧ delta0 < 1 / 2 ∧
      ∀ (W : SmoothCcTensor g 0 2)
        (_hWsymm : ∀ (x : M) (u v : TangentSpace I x),
          smoothCcTensorBilinForm (I := I) g W x u v =
            smoothCcTensorBilinForm (I := I) g W x v u)
        {delta s : Real}, 0 ≤ delta → delta ≤ delta0 →
        (hWbound : metricCauchySchwarzBound (I := I) (M := M) g
          (ccTensorBilinSymm (I := I) g W) delta) →
        s ∈ Set.Icc (0 : Real) 1 →
        (-2 : Real) * tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
            (operatorFieldApply (I := I) (M := M) g 2 2
              (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g
                (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s)) W).toFun ≤
          eta * ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 := by
  classical
  obtain ⟨C0, hC00, hcoeff⟩ := ricciConnectionDifferenceQuadraticCoefficient_fiberNormSq_le (I := I) (M := M) g
  let d : Real := Module.finrank Real E
  let C : Real := d ^ 2 * C0
  let den : Real := 4 * (1 + eta) * (1 + C)
  let delta0 : Real := eta / den
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg d) hC00
  have hden : 0 < den := by
    dsimp only [den]
    positivity
  have hdelta0 : 0 < delta0 := by
    dsimp only [delta0]
    exact div_pos heta hden
  have hdelta0half : delta0 < 1 / 2 := by
    dsimp only [delta0]
    apply (div_lt_iff₀ hden).2
    dsimp only [den]
    nlinarith [mul_nonneg (le_of_lt heta) hC]
  have htwoC : 2 * C ≤ den := by
    dsimp only [den]
    nlinarith [mul_nonneg (le_of_lt heta) hC]
  have hbudget0 : 2 * C * delta0 ≤ eta := by
    dsimp only [delta0]
    rw [show 2 * C * (eta / den) = (2 * C * eta) / den by ring]
    apply (div_le_iff₀ hden).2
    calc
      2 * C * eta ≤ den * eta :=
        mul_le_mul_of_nonneg_right htwoC (le_of_lt heta)
      _ = eta * den := by ring
  refine ⟨delta0, hdelta0, hdelta0half, ?_⟩
  intro W hWsymm delta s hdelta0' hdeltaCap hWbound hs
  let P : SmoothCcTensor g 0 2 := s • W
  let gm : SmoothRiemannianMetric I M :=
    metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s
  let D : SmoothCcTensor g 0 3 :=
    iteratedCovGrad (I := I) g 0 2 1 W
  let F : SmoothCcTensor g 2 2 := ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g gm
  let U : SmoothCcTensor g 0 2 :=
    operatorFieldApply (I := I) (M := M) g 2 2 F W
  let mu := riemannianVolumeMeasure (I := I) (M := M) g
  have hdeltaHalf : delta ≤ 1 / 2 :=
    hdeltaCap.trans hdelta0half.le
  have hdeltaLt : delta < 1 :=
    lt_of_le_of_lt hdeltaHalf (by norm_num)
  have hsSmall : s ∈ metricPerturbationPathDomain delta 0 :=
    Icc_subset_metricPerturbationPathDomain hdeltaLt (by norm_num) hs
  have htie : ∀ (y : M) (u v : TangentSpace I y),
      gm.inner y u v = g.inner y u v +
        ccTensorBilinSymm (I := I) g P y u v := by
    intro y u v
    have hpath := metricPerturbationPath_inner_of_mem (I := I) (M := M)
      g W 0 hWbound (zero_metricPerturbation_bound (I := I) (M := M) g)
      hsSmall y u v
    simpa only [gm, metricPerturbationPathFromZero, P, convexPerturbation, smul_zero,
      zero_add] using hpath
  have hsabs : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]
    exact hs.2
  have hs2 : s ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - s) * (1 + s) :=
      mul_nonneg (sub_nonneg.mpr hs.2) (by linarith [hs.1])
    nlinarith
  have hPraw := gFibreOpBound_ccTensorBilinSymm_smul
    (I := I) (M := M) g s W hWbound
  have hrad : |s| * delta ≤ delta := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hsabs) hdelta0']
  have hPbound : metricCauchySchwarzBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g P) delta :=
    aa_bound_mono (I := I) (M := M) g P hrad
      (by simpa only [P] using hPraw)
  have hgrad : ∀ y : M,
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          ((iteratedCovGrad (I := I) g 0 2 1 P).toSection y) ≤
        riemannianFiberNormSq (I := I) (M := M) g 0 3 y
          (D.toSection y) := by
    intro y
    rw [show iteratedCovGrad (I := I) g 0 2 1 P = s • D from by
      simp only [P, D, iteratedCovGrad_smul]]
    rw [SmoothCcTensor.toSection_smul]
    change riemannianFiberNormSq (I := I) (M := M) g 0 3 y
        (s • D.toSection y) ≤
      riemannianFiberNormSq (I := I) (M := M) g 0 3 y (D.toSection y)
    rw [DifferentialGeometry.TensorMetric.riemannianFiberNormSq_smul]
    exact mul_le_of_le_one_left
      (riemannianFiberNormSq_nonneg (I := I) (M := M) g 0 3 y _) hs2
  have hFraw := hcoeff gm P htie hdeltaHalf hdelta0' hPbound
  have hF : ∀ x : M,
      riemannianFiberNormSq (I := I) (M := M) g 2 2 x
          (F.toSection x) ≤
        C0 ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ^ 2 := by
    intro x
    let qP : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      ((iteratedCovGrad (I := I) g 0 2 1 P).toSection x)
    let qD : Real := riemannianFiberNormSq (I := I) (M := M) g 0 3 x
      (D.toSection x)
    have hqP0 : 0 ≤ qP := riemannianFiberNormSq_nonneg
      (I := I) (M := M) g 0 3 x _
    have hqD0 : 0 ≤ qD := riemannianFiberNormSq_nonneg
      (I := I) (M := M) g 0 3 x _
    have hq : qP ≤ qD := by simpa only [qP, qD] using hgrad x
    have hq2 : qP ^ 2 ≤ qD ^ 2 := by nlinarith
    calc
      _ ≤ C0 ^ 2 * qP ^ 2 := by
        simpa only [F, gm, qP] using hFraw x
      _ ≤ C0 ^ 2 * qD ^ 2 :=
        mul_le_mul_of_nonneg_left hq2 (sq_nonneg C0)
      _ = C0 ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ^ 2 := by rfl
  have hWfix : ccTensor02Symm (I := I) (M := M) g W = W :=
    ccTensor02Symm_eq_self g W hWsymm
  have hWpt := riemannianFiberNormSq_tensorSymmetrization_le_finrank_sq_mul_sq g W hWbound
  rw [hWfix] at hWpt
  have hpt : ∀ x : M,
      |tensorInnerPointwise (I := I) (M := M) g 0 2 x
        (W.toFun x) (U.toFun x)| ≤
      C * delta ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (D.toSection x) := by
    intro x
    have h := aa_pair_point (I := I) (M := M) g W F hC00
      hWpt hF x
    simpa only [U, D, C, d, mul_assoc] using h
  have hcross :=
    DifferentialGeometry.Integral.L2.SmoothCcTensor.integrable_inner_cross
      (I := I) (M := M) W U
  have hsqint := integrable_riemannianFiberNormSq_toSection
    (I := I) (M := M) g 0 3 D
  have hrhsint : Integrable
      (fun x => C * delta ^ 2 *
        riemannianFiberNormSq (I := I) (M := M) g 0 3 x
          (D.toSection x)) mu := hsqint.const_mul (C * delta ^ 2)
  have habs :
      |tensorL2Inner (I := I) (M := M) g 0 2 W.toFun U.toFun| ≤
        C * delta ^ 2 * ‖D‖ ^ 2 := by
    unfold tensorL2Inner
    calc
      |∫ x, tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (W.toFun x) (U.toFun x) ∂mu| ≤
        ∫ x, |tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (W.toFun x) (U.toFun x)| ∂mu := abs_integral_le_integral_abs
      _ ≤ ∫ x, C * delta ^ 2 *
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ∂mu := integral_mono hcross.abs hrhsint hpt
      _ = C * delta ^ 2 * ∫ x,
          riemannianFiberNormSq (I := I) (M := M) g 0 3 x
            (D.toSection x) ∂mu := by rw [integral_const_mul]
      _ = C * delta ^ 2 * ‖D‖ ^ 2 := by
        have hnorm :=
          tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs
            (I := I) (M := M) g 0 3 D
        simpa only [SmoothCcTensor.norm_def] using
          congrArg (fun z : Real => C * delta ^ 2 * z) hnorm.symm
  have hdeltaOne : delta ≤ 1 :=
    hdeltaHalf.trans (by norm_num)
  have hdeltaSq : delta ^ 2 ≤ delta := by
    nlinarith [mul_nonneg hdelta0' (sub_nonneg.mpr hdeltaOne)]
  have hsmall : 2 * C * delta ^ 2 ≤ eta := by
    calc
      2 * C * delta ^ 2 ≤ 2 * C * delta :=
        mul_le_mul_of_nonneg_left hdeltaSq (mul_nonneg (by norm_num) hC)
      _ ≤ 2 * C * delta0 :=
        mul_le_mul_of_nonneg_left hdeltaCap (mul_nonneg (by norm_num) hC)
      _ ≤ eta := hbudget0
  dsimp only [U, F, gm, D] at habs ⊢
  calc
    (-2 : Real) * tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
        (operatorFieldApply (I := I) (M := M) g 2 2
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g
            (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s)) W).toFun ≤
      2 * |tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
        (operatorFieldApply (I := I) (M := M) g 2 2
          (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g
            (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s)) W).toFun| := by
        nlinarith [neg_le_abs (tensorL2Inner (I := I) (M := M) g 0 2 W.toFun
          (operatorFieldApply (I := I) (M := M) g 2 2
            (ricciConnectionDifferenceQuadraticTerm (I := I) (M := M) g
              (metricPerturbationPathFromZero (I := I) (M := M) g W hWbound s)) W).toFun)]
    _ ≤ 2 * (C * delta ^ 2 *
        ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2) :=
      mul_le_mul_of_nonneg_left habs (by norm_num)
    _ = (2 * C * delta ^ 2) *
        ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 := by ring
    _ ≤ eta * ‖iteratedCovGrad (I := I) g 0 2 1 W‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)

end Spectral
end Analysis
end DifferentialGeometry

end
