/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.DirichletGap
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bochner.LaplacianIterateLadder
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.SpectralSeriesSecondOrderSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.LinearMap
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.SlotSwapEquivariance

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem finite_pair_split
    (g : SmoothRiemannianMetric I M)
    (F : Finset
      (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
        (I := I) (M := M) g 0 2))
    (c : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2 → ℝ)
    (A : SmoothCcTensor g 0 2) (a b : ℕ) :
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
        (c i * tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (SmoothCcTensor.toL2 A) i) =
      tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 b
          (finiteEigenCombo (I := I) (M := M) g F c)).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 a A).toFun := by
  classical
  have hcoeff
      (i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
        (I := I) (M := M) g 0 2) :
      tensorL2Coeff (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
          (SmoothCcTensor.toL2
            (finiteEigenCombo (I := I) (M := M) g F c)) i =
        (if i ∈ F then c i else 0) := by
    rw [SmoothCcTensor.toL2_apply]
    exact finiteEigenCombo_tensorL2Coeff (I := I) (M := M) g F c i
  have hzero : ∀ i ∉ F,
      tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2
                (finiteEigenCombo (I := I) (M := M) g F c)) i *
            tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2 A) i) = 0 := by
    intro i hi
    rw [hcoeff i, ite_eq_right hi, zero_mul, mul_zero]
  calc
    ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (c i * tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 A) i) =
        ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2
                (finiteEigenCombo (I := I) (M := M) g F c)) i *
            tensorL2Coeff (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
              (SmoothCcTensor.toL2 A) i) := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [hcoeff i, ite_eq_left hi]
    _ = ∑' i,
          tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
            (tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
                (SmoothCcTensor.toL2
                  (finiteEigenCombo (I := I) (M := M) g F c)) i *
              tensorL2Coeff (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
                (SmoothCcTensor.toL2 A) i) := (tsum_eq_sum hzero).symm
    _ = _ := ccTensorToHs_inner_split g a b (finiteEigenCombo g F c) A

omit [CompactSpace M] [I.Boundaryless] [SigmaCompactSpace M] in
private theorem connIter_smul
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (theta : ℝ)
    (T : SmoothCcTensor g r s) :
    oneMinusConnLapSmoothIter (I := I) g r s k (theta • T) =
      theta • oneMinusConnLapSmoothIter (I := I) g r s k T := by
  induction k with
  | zero => simp only [oneMinusConnLapSmoothIter_zero]
  | succ k ih =>
      rw [oneMinusConnLapSmoothIter_succ, ih, oneMinusConnLapSmoothIter_succ]
      unfold oneMinusConnLapSmooth
      have hraw :
          rawTensorConnLapSmooth (I := I) g r s
              (theta • oneMinusConnLapSmoothIter (I := I) g r s k T) =
            theta • rawTensorConnLapSmooth (I := I) g r s
              (oneMinusConnLapSmoothIter (I := I) g r s k T) := by
        change rawConnLapLin (I := I) g r s
              (theta • oneMinusConnLapSmoothIter (I := I) g r s k T) =
            theta • rawConnLapLin (I := I) g r s
              (oneMinusConnLapSmoothIter (I := I) g r s k T)
        exact map_smul (rawConnLapLin (I := I) g r s) theta
          (oneMinusConnLapSmoothIter (I := I) g r s k T)
      rw [hraw, smul_sub]

omit [SigmaCompactSpace M] in
private theorem connIter_ccTensor02Symm
    (g : SmoothRiemannianMetric I M) (k : ℕ) (T : SmoothCcTensor g 0 2) :
    oneMinusConnLapSmoothIter (I := I) g 0 2 k
        (ccTensor02Symm (I := I) (M := M) g T) =
      ccTensor02Symm (I := I) (M := M) g
        (oneMinusConnLapSmoothIter (I := I) g 0 2 k T) := by
  induction k with
  | zero => simp only [oneMinusConnLapSmoothIter_zero]
  | succ k ih =>
      have hraw :
          rawTensorConnLapSmooth (I := I) g 0 2
              (ccTensor02Symm (I := I) (M := M) g
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) =
            ccTensor02Symm (I := I) (M := M) g
              (rawTensorConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) := by
        unfold ccTensor02Symm
        have hsmul :
            rawTensorConnLapSmooth (I := I) g 0 2
                ((1 / 2 : ℝ) •
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                      (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))) =
              (1 / 2 : ℝ) • rawTensorConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) := by
          change rawConnLapLin (I := I) g 0 2
                ((1 / 2 : ℝ) •
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                    domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                      (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))) =
              (1 / 2 : ℝ) • rawConnLapLin (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))
          exact map_smul (rawConnLapLin (I := I) g 0 2) (1 / 2 : ℝ) _
        have hadd :
            rawTensorConnLapSmooth (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) =
              rawTensorConnLapSmooth (I := I) g 0 2
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T) +
                rawTensorConnLapSmooth (I := I) g 0 2
                  (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) := by
          change rawConnLapLin (I := I) g 0 2
                (oneMinusConnLapSmoothIter (I := I) g 0 2 k T +
                  domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T)) =
              rawConnLapLin (I := I) g 0 2
                  (oneMinusConnLapSmoothIter (I := I) g 0 2 k T) +
                rawConnLapLin (I := I) g 0 2
                  (domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
                    (oneMinusConnLapSmoothIter (I := I) g 0 2 k T))
          exact map_add (rawConnLapLin (I := I) g 0 2) _ _
        rw [hsmul, hadd,
          rawTensorConnLapSmooth_domDomCongrSection (I := I) (M := M) g
            (Equiv.swap (0 : Fin 2) 1)]
      rw [oneMinusConnLapSmoothIter_succ, oneMinusConnLapSmoothIter_succ, ih]
      unfold oneMinusConnLapSmooth
      rw [hraw]
      exact (ccTensor02Symm_sub (I := I) (M := M) g _ _).symm

theorem finite_symm_scale
    (g : SmoothRiemannianMetric I M)
    (F : Finset
      (DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
        (I := I) (M := M) g 0 2))
    (c : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx
      (I := I) (M := M) g 0 2 → ℝ)
    (A : SmoothCcTensor g 0 2) (a b : ℕ) (theta : ℝ)
    (hA : ccTensor02Symm (I := I) (M := M) g A = A) :
    theta * (∑ i ∈ F,
        tensorSobolevWeight (I := I) (M := M) i (((a + b : ℕ) : ℝ)) *
          (c i * tensorL2Coeff (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 2)
            (SmoothCcTensor.toL2 A) i)) =
      tensorL2Inner (I := I) (M := M) g 0 2
        (oneMinusConnLapSmoothIter (I := I) g 0 2 b
          (theta • ccTensor02Symm (I := I) (M := M) g
            (finiteEigenCombo (I := I) (M := M) g F c))).toFun
        (oneMinusConnLapSmoothIter (I := I) g 0 2 a A).toFun := by
  rw [finite_pair_split (I := I) (M := M) g F c A a b]
  have hsymmA :
      ccTensor02Symm (I := I) (M := M) g
          (oneMinusConnLapSmoothIter (I := I) g 0 2 a A) =
        oneMinusConnLapSmoothIter (I := I) g 0 2 a A := by
    rw [← connIter_ccTensor02Symm (I := I) (M := M) g a A, hA]
  have hsymm_pair (S T : SmoothCcTensor g 0 2) :
      tensorL2Inner (I := I) (M := M) g 0 2
          (ccTensor02Symm (I := I) (M := M) g S).toFun T.toFun =
        tensorL2Inner (I := I) (M := M) g 0 2
          S.toFun (ccTensor02Symm (I := I) (M := M) g T).toFun := by
    rw [← SmoothCcTensor.inner_def (I := I) (M := M),
      ← SmoothCcTensor.inner_def (I := I) (M := M)]
    unfold ccTensor02Symm
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_domDomCongrSection_swap (I := I) (M := M) g]
  rw [connIter_smul (I := I) (M := M),
    connIter_ccTensor02Symm (I := I) (M := M), SmoothCcTensor.toFun_smul,
    tensorL2Inner_smul_left, hsymm_pair, hsymmA]

theorem finite_repr_norm
    (g : SmoothRiemannianMetric I M) (s m : ℕ)
    (T : TensorHs g 0 s 0) (hT : (Function.support T.coeff).Finite)
    {S : Finset (Parabolic.TensorHeatEquation.TensorEigenIdx g 0 s)} (hS : hT.toFinset ⊆ S) :
    ‖ccTensorToHs g s (m : ℝ) (tensorHsSmoothRepr T hT)‖ ^ 2 =
      ∑ i ∈ S, tensorSobolevWeight i (m : ℝ) * (T.coeff i) ^ 2 := by
  rw [TensorHs.norm_sq_eq_tsum]
  simp_rw [ccTensorToHs_coeff, SmoothCcTensor.toL2_apply,
    tensorHsSmoothRepr_toL2 (le_refl (0 : ℝ)) T hT,
    tensorHsToL2_tensorL2Coeff (le_refl (0 : ℝ))]
  refine tsum_eq_sum (fun i hi => ?_)
  have hz : T.coeff i = 0 := by
    by_contra hn
    exact hi (hS (hT.mem_toFinset.mpr (Function.mem_support.mpr hn)))
  simp [hz]

theorem finite_cc_pair
    (g : SmoothRiemannianMetric I M) (s n : ℕ)
    (T : TensorHs g 0 s 0) (hT : (Function.support T.coeff).Finite)
    {S : Finset (Parabolic.TensorHeatEquation.TensorEigenIdx g 0 s)} (hS : hT.toFinset ⊆ S)
    (A : SmoothCcTensor g 0 s) :
    ∑ i ∈ S, tensorSobolevWeight i (n : ℝ) *
      (T.coeff i * tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 s)
        (SmoothCcTensor.toL2 A) i) =
      tensorL2Inner g 0 s
        (oneMinusConnLapSmoothIter g 0 s n (tensorHsSmoothRepr T hT)).toFun A.toFun := by
  have h := ccTensorToHs_inner_split g 0 n (tensorHsSmoothRepr T hT) A
  rw [zero_add, oneMinusConnLapSmoothIter_zero, TensorHs.inner_def] at h
  simp_rw [ccTensorToHs_coeff, SmoothCcTensor.toL2_apply (tensorHsSmoothRepr T hT),
    tensorHsSmoothRepr_toL2 (le_refl (0 : ℝ)) T hT,
    tensorHsToL2_tensorL2Coeff (le_refl (0 : ℝ))] at h
  rw [← h]
  refine (tsum_eq_sum (s := S) (fun i hi => ?_)).symm
  have hz : T.coeff i = 0 := by
    by_contra hn
    exact hi (hS (hT.mem_toFinset.mpr (Function.mem_support.mpr hn)))
  simp [hz]

/-- A jet energy bound on the smooth core gives one constant for every Galerkin
space. The finite set may strictly contain the support of the coefficients. -/
theorem finite_cc_energy_le (g : SmoothRiemannianMetric I M) (s n : ℕ)
    {κ C ε : ℝ} (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Finset (Parabolic.TensorHeatEquation.TensorEigenIdx g 0 s)) (T : TensorHs g 0 s 0)
      (hT : (Function.support T.coeff).Finite), hT.toFinset ⊆ S →
      ∀ A : SmoothCcTensor g 0 s,
        (let U := tensorHsSmoothRepr T hT
         tensorL2Inner g 0 s (oneMinusConnLapSmoothIter g 0 s n U).toFun A.toFun ≤
           κ * ‖SmoothCcTensor.toL2 (iteratedCovGrad g 0 s (n + 1) U)‖ ^ 2 +
            C * ((∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad g 0 s j U‖) *
              (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad g 0 s j U‖))) →
        2 * ∑ i ∈ S, tensorSobolevWeight i (n : ℝ) *
          (T.coeff i * tensorL2Coeff (tensorResolventL2_isCompactOperator g 0 s)
            (SmoothCcTensor.toL2 A) i) ≤
        2 * (κ + ε) * (∑ i ∈ S, tensorSobolevWeight i ((n + 1 : ℕ) : ℝ) * (T.coeff i) ^ 2) +
          D * ∑ i ∈ S, tensorSobolevWeight i (n : ℝ) * (T.coeff i) ^ 2 := by
  obtain ⟨D, hD, habsorb⟩ := cc_dirichlet_jet_energy_le g s n hκ hC hε
  refine ⟨2 * D, by positivity, fun S T hT hS A hA => ?_⟩
  rw [finite_cc_pair g s n T hT hS A, ← finite_repr_norm g s (n + 1) T hT hS,
    ← finite_repr_norm g s n T hT hS, Nat.cast_add, Nat.cast_one, mul_assoc, mul_assoc,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (hA.trans (habsorb _)) (by norm_num)

end DifferentialGeometry.Analysis.Spectral

end
