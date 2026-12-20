/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.ArbitraryOrderChartSobolev
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.GradientEnergyBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Estimates
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedSobolevQuant

/-! # Spectral growth of weak chart derivatives

The initial L² estimate is independent of frequency, and the first derivative
costs one factor. Differentiating the equation m times uses the solution at
order m and its resolvent at order m + 1. The resolvent supplies two inverse
powers of the frequency, so the same induction advances from m to m + 2.
-/

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)

/-- The natural order-k scale for a single mode. -/
def eigenvectorSobolevEnergy (k : ℕ) (i : TensorEigenIdx (I := I) g r s) : ℝ≥0∞ :=
  ENNReal.ofReal (i.fst.frequency ^ k) * eigenvectorEnergy g r s i

omit [CompleteSpace E]

lemma eigenvectorSobolevEnergy_mono {m n : ℕ} (h : m ≤ n)
    (i : TensorEigenIdx (I := I) g r s) :
    eigenvectorSobolevEnergy g r s m i ≤ eigenvectorSobolevEnergy g r s n i :=
  mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ i.fst.one_le_frequency h)) _

lemma eigenvectorSobolevEnergy_add_two (m : ℕ) (i : TensorEigenIdx (I := I) g r s) :
    eigenvectorSobolevEnergy g r s (m + 2) i =
      ENNReal.ofReal i.fst.val⁻¹ * eigenvectorSobolevEnergy g r s m i := by
  unfold eigenvectorSobolevEnergy
  rw [pow_add, i.fst.frequency_sq, mul_comm _ i.fst.val⁻¹,
    ENNReal.ofReal_mul (inv_pos.mpr i.fst.val_pos).le, mul_assoc]

private lemma eigenvectorSobolevEnergy_resolvent (m : ℕ)
    (i : TensorEigenIdx (I := I) g r s) :
    ENNReal.ofReal i.fst.val * eigenvectorSobolevEnergy g r s (m + 1) i ≤
      eigenvectorSobolevEnergy g r s m i := by
  refine (mul_le_mul_right (eigenvectorSobolevEnergy_mono g r s (Nat.le_succ (m + 1)) i) _).trans ?_
  rw [eigenvectorSobolevEnergy_add_two, ← mul_assoc, ← ENNReal.ofReal_mul i.fst.val_pos.le,
    mul_inv_cancel₀ i.fst.val_ne_zero, ENNReal.ofReal_one, one_mul]

private abbrev ChartEstimate (m : ℕ) :=
  ∀ (α : M) (P : TensorCompIdx (E := E) r s),
    PouWkpBound (I := I) α m (eigenvectorSobolevEnergy g r s m)
      (fun i => eigenvectorChartComponentFun g r s i α P)

private lemma chartEstimate_zero : ChartEstimate g r s 0 := by
  intro α P
  refine ⟨fun i => eigenvector_chartComponent_memWkp_arbitrary g r s i 0 α P,
    fun i => eigenvectorChartComponentFun_ae_zero_off_chartCutoffSupport g r s i α P, ?_⟩
  let T := tensorL2ChartComponentCLM g r s α P
  refine ENNReal.HasPolynomialBound.of_uniform (norm_nonneg T) fun i => ?_
  let v := tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i
  rw [wkpNorm_zero, eigenvectorSobolevEnergy, pow_zero, ENNReal.ofReal_one, one_mul]
  change eLpNorm (T v) 2 (chartLebesgueMeasure (I := I) α) ≤
    ENNReal.ofReal ‖T‖ * ENNReal.ofReal ‖v‖
  rw [← Lp.enorm_def, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (T.le_opNorm v)

private lemma chartEstimate_one : ChartEstimate g r s 1 := by
  intro α P
  refine ⟨fun i => eigenvector_chartComponent_memWkp_arbitrary g r s i 1 α P,
    fun i => eigenvectorChartComponentFun_ae_zero_off_chartCutoffSupport g r s i α P, ?_⟩
  have h0 := (chartEstimate_zero g r s α P).2.2.mono_envelope
    (eigenvectorSobolevEnergy_mono g r s (Nat.zero_le 1))
  have h1 (j : Fin (Module.finrank ℝ E)) :
      ENNReal.HasPolynomialBound (fun _ => 1) (eigenvectorSobolevEnergy g r s 1)
        (fun i => eLpNorm (eigenvectorChartWeakPartial g r s i α P j) 2
          (volume.restrict (chartTargetEuclid (I := I) α))) := by
    obtain ⟨C, hC, h⟩ := eigenvectorChartWeakPartial_eLpNorm_le g r s α P j
    refine ENNReal.HasPolynomialBound.of_uniform hC fun i => ?_
    rw [eigenvectorSobolevEnergy, pow_one, ← mul_assoc, ← ENNReal.ofReal_mul hC]
    exact h i
  refine (h0.add (ENNReal.HasPolynomialBound.sum Finset.univ (fun j _ => h1 j)
    (fun _ => le_rfl)) (fun _ => le_rfl)).mono fun i => ?_
  rw [wkpNorm_zero]
  exact ((eigenvectorChartData g r s i α P).firstOrderNorm_eq
    ((eigenvectorChartData g r s i α P).weakPartial_ae_eq_chosen .rfl
      (eigenvector_chartComponent_memWkp_arbitrary g r s i 1 α P).memW1p)).symm.le

private lemma chartEstimate_step (m : ℕ) (h0 : ChartEstimate g r s m)
    (h1 : ChartEstimate g r s (m + 1)) : ChartEstimate g r s (m + 2) := by
  intro α P
  classical
  have hp : ∀ i, eigenvectorResolventChartWkpRegularity g r s i m :=
    fun i β Q => (eigenvectorChartComponent_memWkp_iff_resolvent g r s i _ β Q).mp
      ((h1 β Q).1 i)
  have hf := eigenvectorChartRHSWkpControl_of_components g r s α P m
    (eigenvectorSobolevEnergy_resolvent g r s m) (h0 α P).2.2 h1
  have hx := hf.scale (fun i => ENNReal.ofReal i.fst.val⁻¹)
    (fun i => (eigenvectorSobolevEnergy_add_two g r s m i).symm.le)
  have hu := (h1 α P).2.2.mono_envelope
    (eigenvectorSobolevEnergy_mono g r s (Nat.le_succ (m + 1)))
  choose D hD hd using fun δ : Fin m → Fin (Module.finrank ℝ E) =>
    (eigenvectorChartRHSDiff_weighted g r s α P δ (fun _ => le_rfl) _ hp hx hu).uniform
  obtain ⟨A, hA, ha⟩ := hu.uniform
  obtain ⟨C, _, h⟩ := estimate_iteratedChartSource g α
  refine ⟨fun i => eigenvector_chartComponent_memWkp_arbitrary g r s i _ α P,
    (h1 α P).2.1, ENNReal.HasPolynomialBound.of_uniform
      (mul_nonneg (show (0 : ℝ) ≤ max 1 C from le_max_of_le_left zero_le_one)
        (add_nonneg hA (Finset.sum_nonneg (s := Finset.univ) fun δ _ => hD δ))) fun i => ?_⟩
  refine wkpNorm_le_of_iterWeakPartial_estimate m 1 2 (C := C) D hA hD (ha i) fun δ => ?_
  exact (h (eigenvectorChartData g r s i α P) δ .rfl ((h1 α P).1 i) ((h1 α P).2.1 i)
    (eigenvectorChartRHS_memWkp g r s i α P m (hp i))).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hd δ i)) zero_le)

/-- The k-th chart norm grows at most as the k-th power of frequency. -/
theorem eigenvectorChartComponent_hasWkpBound (k : ℕ) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    PouWkpBound (I := I) α k (eigenvectorSobolevEnergy g r s k)
      (fun i => eigenvectorChartComponentFun g r s i α P) := by
  have h (m : ℕ) : ChartEstimate g r s m ∧ ChartEstimate g r s (m + 1) := by
    induction m with
    | zero => exact ⟨chartEstimate_zero g r s, chartEstimate_one g r s⟩
    | succ m ih => exact ⟨ih.2, chartEstimate_step g r s m ih.1 ih.2⟩
  exact (h k).1 α P

/-- At order 2k the power of the shifted Laplace eigenvalue is k. -/
theorem eigenvectorChartComponent_even_bound (k : ℕ) (α : M)
    (P : TensorCompIdx (E := E) r s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eigenvectorChartComponentWkpNorm g r s i α P (2 * k) ≤
        ENNReal.ofReal (C * i.fst.val⁻¹ ^ k) * eigenvectorEnergy g r s i := by
  obtain ⟨C, hC, h⟩ := (eigenvectorChartComponent_hasWkpBound g r s (2 * k) α P).2.2.uniform
  refine ⟨C, hC, fun i => ?_⟩
  rw [ENNReal.ofReal_mul hC, mul_assoc, ← i.fst.frequency_even_pow k]
  exact h i

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
