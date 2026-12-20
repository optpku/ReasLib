/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.RoughLaplacianSecondDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.HomFieldActionJets
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Pointwise.FirstOrder.Section

/-! # The rough Laplacian on covariant jets

Commuting the Laplacian through a derivative adds a first-order curvature
term. The same induction controls the L² norm and the squared fibre norm.
Their triangle estimates have factors one and two, respectively.
-/

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Tensor
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


omit [SigmaCompactSpace M] in
theorem exists_iteratedCovGrad_pointwiseTensorCurv_fiberNormSq_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s) (x : M),
        riemannianFiberNormSq g 0 (s + 1 + p) x
          ((iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv g s S)).toSection x) ≤
        K p * ∑ a ∈ Finset.range (p + 2), riemannianFiberNormSq g 0 (s + a) x
          ((iteratedCovGrad g 0 s a S).toSection x) := by
  obtain ⟨H_R, H_dR, hsec⟩ :=
    exists_pointwiseTensorCurv_firstOrder_homField_section (I := I) (M := M) g s
  obtain ⟨ccR, hccR_nn, hccR⟩ :=
    exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g 0 s 1 (s + 1) H_R
  obtain ⟨ccdR, hccdR_nn, hccdR⟩ :=
    exists_homTensorRSFieldApply_on_jet_iteratedCovGrad_window_bound (I := I) (M := M) g 0 s 0 (s + 1) H_dR
  refine ⟨fun p => 2 * ccR p + 2 * ccdR p, fun p =>
    add_nonneg (mul_nonneg (by norm_num) (hccR_nn p))
      (mul_nonneg (by norm_num) (hccdR_nn p)), fun p S x => ?_⟩
  let f := fun a => riemannianFiberNormSq g 0 (s + a) x
    ((iteratedCovGrad g 0 s a S).toSection x)
  have hf : ∀ a, 0 ≤ f a := fun a => riemannianFiberNormSq_nonneg g 0 (s + a) x _
  have hR : (∑ i ∈ Finset.range (1 + p), f (i + 1)) ≤
      ∑ i ∈ Finset.range (p + 2), f i := by
    rw [Nat.one_add, Finset.sum_range_succ' f (p + 1)]
    exact le_add_of_nonneg_right (hf _)
  have hdR : (∑ i ∈ Finset.range (1 + p), f i) ≤
      ∑ i ∈ Finset.range (p + 2), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => hf i)
  rw [hsec S, iteratedCovGrad_add, SmoothCcTensor.toSection_add, add_mul, mul_assoc, mul_assoc]
  refine (riemannianFiberNormSq_add_le g 0 (s + 1 + p) x _ _).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((hccR S p x).trans
      (mul_le_mul_of_nonneg_left hR (hccR_nn p))) (by norm_num))
    (mul_le_mul_of_nonneg_left ((hccdR S p x).trans
      (mul_le_mul_of_nonneg_left hdR (hccdR_nn p))) (by norm_num))

theorem exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ K : ℕ → ℝ, (∀ p, 0 ≤ K p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv (I := I) (M := M) g s S)‖ ≤
          K p * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 s a S‖ := by
  obtain ⟨K, hK, hk⟩ := exists_iteratedCovGrad_pointwiseTensorCurv_fiberNormSq_le g s
  refine ⟨fun p => Real.sqrt (K p), fun _ => Real.sqrt_nonneg _, fun p S => ?_⟩
  refine tensorL2Norm_le_of_pointwise_fiberNormSq_bound_sum g (p + 2) (fun a => s + a)
    (fun a => iteratedCovGrad g 0 s a S)
    (iteratedCovGrad g 0 (s + 1) p (pointwiseTensorCurv g s S))
    (Real.sqrt (K p)) (Real.sqrt_nonneg _) ?_
  rw [Real.sq_sqrt (hK p)]
  exact hk p S

/-- The curvature coefficient at each rank is evaluated at the number of
derivatives still to be commuted. -/
def roughLapCommutatorCoeff (D : ℝ) (K : ℕ → ℕ → ℝ) (s : ℕ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, p => D * (K (s + m) p + roughLapCommutatorCoeff D K s m (p + 1))

theorem roughLapCommutatorCoeff_nonneg {D : ℝ} {K : ℕ → ℕ → ℝ}
    (hD : 0 ≤ D) (hK : ∀ s p, 0 ≤ K s p) (s m p : ℕ) :
    0 ≤ roughLapCommutatorCoeff D K s m p := by
  induction m generalizing p with
  | zero => exact le_rfl
  | succ m ih => exact mul_nonneg hD (add_nonneg (hK _ _) (ih _))

section

variable (g : SmoothRiemannianMetric I M)
  (F : ∀ s, SmoothCcTensor g 0 s → ℝ) (D : ℝ)
  (hD : 0 ≤ D) (hf : ∀ s S, 0 ≤ F s S) (hz : ∀ s, F s 0 = 0)
  (ha : ∀ s A B, F s (A + B) ≤ D * F s A + D * F s B)
  (K : ℕ → ℕ → ℝ) (hK : ∀ r p, 0 ≤ K r p)
  (hcurv : ∀ r p S, F (r + 1 + p)
      (iteratedCovGrad g 0 (r + 1) p (pointwiseTensorCurv g r S)) ≤
    K r p * ∑ a ∈ Finset.range (p + 2), F (r + a) (iteratedCovGrad g 0 r a S))

include hD hf hz ha hK hcurv

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedRoughLapGrad_commutator_le (s m p : ℕ) (S : SmoothCcTensor g 0 s) :
    F (s + m + p)
      (iteratedCovGrad g 0 (s + m) p
        (rawTensorConnLapSmooth g 0 (s + m) (iteratedCovGrad g 0 s m S) -
          iteratedCovGrad g 0 s m (rawTensorConnLapSmooth g 0 s S))) ≤
    roughLapCommutatorCoeff D K s m p *
      ∑ a ∈ Finset.range (m + p + 1), F (s + a) (iteratedCovGrad g 0 s a S) := by
  induction m generalizing p with
  | zero =>
    have hzero : iteratedCovGrad g 0 s p 0 = 0 := by
      simpa using iteratedCovGrad_sub g 0 s p 0 0
    simp only [iteratedCovGrad_zero, Nat.add_zero, sub_self, hzero, hz,
      roughLapCommutatorCoeff, zero_mul, le_refl]
  | succ m ih =>
    let V := iteratedCovGrad g 0 s m S
    let W := rawTensorConnLapSmooth g 0 (s + m) V -
      iteratedCovGrad g 0 s m (rawTensorConnLapSmooth g 0 s S)
    have hsplit :
        rawTensorConnLapSmooth g 0 (s + (m + 1)) (iteratedCovGrad g 0 s (m + 1) S) -
          iteratedCovGrad g 0 s (m + 1) (rawTensorConnLapSmooth g 0 s S) =
        pointwiseTensorCurv g (s + m) V + covGrad g 0 (s + m) W := by
      dsimp only [W]
      rw [iteratedCovGrad_succ g 0 s m S,
        iteratedCovGrad_succ g 0 s m (rawTensorConnLapSmooth g 0 s S)]
      change rawTensorConnLapSmooth g 0 (s + m + 1) (covGrad g 0 (s + m) V) -
        covGrad g 0 (s + m) (iteratedCovGrad g 0 s m (rawTensorConnLapSmooth g 0 s S)) = _
      rw [pointwiseTensorCurv_commutator_eq g (s + m) V, covGrad_sub]
      abel
    rw [hsplit, iteratedCovGrad_add, roughLapCommutatorCoeff, mul_add, add_mul,
      mul_assoc, mul_assoc]
    refine (ha _ _ _).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hD)
      (mul_le_mul_of_nonneg_left ?_ hD))
    · refine (hcurv (s + m) p V).trans (mul_le_mul_of_nonneg_left ?_ (hK _ _))
      rw [show m + 1 + p + 1 = p + 1 + m + 1 by omega]
      exact sum_iteratedCovGrad_comp_le g (p + 1) m S F hf
    · have h := iteratedCovGrad_comp_apply g 0 (s + m) 1 p W F
      rw [Nat.add_comm 1 p] at h
      refine h.le.trans ?_
      rw [show m + 1 + p + 1 = m + (p + 1) + 1 by omega]
      exact ih (p + 1)

omit [CompactSpace M] [SigmaCompactSpace M] in
theorem iteratedCovGrad_rawConnLap_le
    (hneg : ∀ r S, F r (-S) = F r S) (L : ℝ) (hL : 0 ≤ L)
    (hlap : ∀ r S, F r (rawTensorConnLapSmooth g 0 r S) ≤
      L * F (r + 2) (iteratedCovGrad g 0 r 2 S))
    (s a : ℕ) (S : SmoothCcTensor g 0 s) :
    F (s + a) (iteratedCovGrad g 0 s a (rawTensorConnLapSmooth g 0 s S)) ≤
      D * (L + roughLapCommutatorCoeff D K s a 0) *
        ∑ j ∈ Finset.range (a + 3), F (s + j) (iteratedCovGrad g 0 s j S) := by
  let V := rawTensorConnLapSmooth g 0 (s + a) (iteratedCovGrad g 0 s a S)
  let W := iteratedCovGrad g 0 s a (rawTensorConnLapSmooth g 0 s S)
  have h := iteratedRoughLapGrad_commutator_le g F D hD hf hz ha K hK hcurv s a 0 S
  rw [iteratedCovGrad_zero] at h
  have ht := ha (s + a) V (-(V - W))
  rw [hneg, show V + -(V - W) = W by abel] at ht
  rw [mul_add, add_mul, mul_assoc, mul_assoc]
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hD)
    (mul_le_mul_of_nonneg_left ?_ hD))
  · refine (hlap _ _).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [iteratedCovGrad_comp_apply g 0 s a 2 S F]
    exact Finset.single_le_sum (f := fun j => F (s + j) (iteratedCovGrad g 0 s j S))
      (fun j _ => hf _ _) (Finset.mem_range.mpr (by omega))
  · refine h.trans (mul_le_mul_of_nonneg_left ?_
      (roughLapCommutatorCoeff_nonneg hD hK _ _ _))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun _ _ _ => hf _ _)

end

section

variable (g : SmoothRiemannianMetric I M) (K : ℕ → ℕ → ℝ)
  (hK : ∀ r p, 0 ≤ K r p)
  (hcurv : ∀ r p S, ‖iteratedCovGrad g 0 (r + 1) p (pointwiseTensorCurv g r S)‖ ≤
    K r p * ∑ a ∈ Finset.range (p + 2), ‖iteratedCovGrad g 0 r a S‖)

include hK hcurv

omit [CompactSpace M] in
theorem iteratedRoughLapGrad_commutator_norm_le_of_curvature
    (s m p : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖iteratedCovGrad g 0 (s + m) p
      (rawTensorConnLapSmooth g 0 (s + m) (iteratedCovGrad g 0 s m S) -
        iteratedCovGrad g 0 s m (rawTensorConnLapSmooth g 0 s S))‖ ≤
      roughLapCommutatorCoeff 1 K s m p *
        ∑ a ∈ Finset.range (m + p + 1), ‖iteratedCovGrad g 0 s a S‖ :=
  iteratedRoughLapGrad_commutator_le g (fun _ V => ‖V‖) 1 zero_le_one
    (fun _ _ => norm_nonneg _) (fun _ => norm_zero) (fun _ A B => by simpa using norm_add_le A B)
    K hK hcurv s m p S

omit [CompactSpace M] in
theorem iteratedCovGrad_rawConnLap_norm_le_of_curvature
    (s a : ℕ) (S : SmoothCcTensor g 0 s) :
    ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth g 0 s S)‖ ≤
      ((Module.finrank ℝ E : ℝ) + roughLapCommutatorCoeff 1 K s a 0) *
        ∑ j ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s j S‖ := by
  simpa only [one_mul] using iteratedCovGrad_rawConnLap_le g (fun _ V => ‖V‖) 1 zero_le_one
    (fun _ _ => norm_nonneg _) (fun _ => norm_zero) (fun _ A B => by simpa using norm_add_le A B)
    K hK hcurv (fun _ _ => norm_neg _) (Module.finrank ℝ E : ℝ) (Nat.cast_nonneg _)
    (rawConnLap_norm_le_finrank_mul_secondCovGrad g) s a S

end

theorem iteratedRoughLapGrad_commutator_l2Norm_le
    (g : SmoothRiemannianMetric I M) (m : ℕ) :
    ∀ s : ℕ, ∃ Cfun : ℕ → ℝ, (∀ p, 0 ≤ Cfun p) ∧
      ∀ (p : ℕ) (S : SmoothCcTensor g 0 s),
        ‖iteratedCovGrad g 0 (s + m) p
            (rawTensorConnLapSmooth (I := I) g 0 (s + m) (iteratedCovGrad g 0 s m S) -
              iteratedCovGrad g 0 s m (rawTensorConnLapSmooth (I := I) g 0 s S))‖ ≤
          Cfun p * ∑ a ∈ Finset.range (m + p + 1), ‖iteratedCovGrad g 0 s a S‖ := by
  choose K hK hcurv using exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le g
  intro s
  exact ⟨roughLapCommutatorCoeff 1 K s m, roughLapCommutatorCoeff_nonneg zero_le_one hK s m,
    iteratedRoughLapGrad_commutator_norm_le_of_curvature g K hK hcurv s m⟩

theorem exists_iteratedCovGrad_rawConnLap_l2Norm_le
    (g : SmoothRiemannianMetric I M) (a : ℕ) :
    ∀ s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ S : SmoothCcTensor g 0 s,
        ‖iteratedCovGrad g 0 s a (rawTensorConnLapSmooth (I := I) g 0 s S)‖ ≤
          C * ∑ b ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s b S‖ := by
  choose K hK hcurv using exists_iteratedCovGrad_pointwiseTensorCurv_l2Norm_le g
  intro s
  exact ⟨(Module.finrank ℝ E : ℝ) + roughLapCommutatorCoeff 1 K s a 0,
    add_nonneg (Nat.cast_nonneg _) (roughLapCommutatorCoeff_nonneg zero_le_one hK _ _ _),
    iteratedCovGrad_rawConnLap_norm_le_of_curvature g K hK hcurv s a⟩

omit [SigmaCompactSpace M] in
theorem exists_iteratedCovGrad_rawConnLap_fiberNormSq_le (g : SmoothRiemannianMetric I M)
    (s a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq g 0 (s + a) x
        ((iteratedCovGrad g 0 s a (rawTensorConnLapSmooth g 0 s W)).toSection x) ≤
      C * ∑ j ∈ Finset.range (a + 3),
        riemannianFiberNormSq g 0 (s + j) x ((iteratedCovGrad g 0 s j W).toSection x) := by
  choose K hK hcurv using exists_iteratedCovGrad_pointwiseTensorCurv_fiberNormSq_le g
  have hD : (0 : ℝ) ≤ 2 := by norm_num
  refine ⟨2 * ((Module.finrank ℝ E : ℝ) ^ 2 + roughLapCommutatorCoeff 2 K s a 0),
    mul_nonneg hD (add_nonneg (sq_nonneg _) (roughLapCommutatorCoeff_nonneg hD hK _ _ _)),
    fun W x => ?_⟩
  let F := fun (r : ℕ) (S : SmoothCcTensor g 0 r) => riemannianFiberNormSq g 0 r x (S.toSection x)
  refine iteratedCovGrad_rawConnLap_le g F 2 hD
    (fun r _ => riemannianFiberNormSq_nonneg g 0 r x _) ?_ ?_ K hK
    (fun r p S => hcurv r p S x) ?_ ((Module.finrank ℝ E : ℝ) ^ 2) (sq_nonneg _) ?_ s a W
  · intro r
    exact DifferentialGeometry.TensorMetric.riemannianFiberNormSq_zero g 0 r x
  · intro r A B
    dsimp only [F]
    rw [SmoothCcTensor.toSection_add]
    exact riemannianFiberNormSq_add_le g 0 r x _ _
  · intro r A
    dsimp only [F]
    rw [SmoothCcTensor.toSection_neg]
    exact DifferentialGeometry.TensorMetric.riemannianFiberNormSq_neg g 0 r x _
  · intro r S
    exact rawConnLap_fiberNormSq_le_secondCovGrad g r S x

/-- A single L² constant controls the whole lower jet of the rough
Laplacian by the jet of order two higher. -/
theorem exists_iteratedCovGrad_rawConnLap_le_sqrt_sum_sq
    (g : SmoothRiemannianMetric I M) (s a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W : SmoothCcTensor g 0 s) (q : ℕ), q ≤ a →
      ‖iteratedCovGrad g 0 s q (rawTensorConnLapSmooth g 0 s W)‖ ≤
        C * Real.sqrt (∑ i ∈ Finset.range (a + 3), ‖iteratedCovGrad g 0 s i W‖ ^ 2) := by
  choose K hK hpt using exists_iteratedCovGrad_rawConnLap_fiberNormSq_le g s
  let B := ∑ q ∈ Finset.range (a + 1), K q
  have hB : 0 ≤ B := Finset.sum_nonneg fun q _ => hK q
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, fun W q hq => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (norm_sq_le_of_riemannianFiberNormSq_le_sum _ (Finset.range (q + 3))
    (fun _ => 0) (fun i => s + i) (fun i => iteratedCovGrad g 0 s i W)
    (hK q) (hpt q W)).trans ?_
  exact mul_le_mul
    (Finset.single_le_sum (f := K) (fun i _ => hK i) (Finset.mem_range.mpr (by omega)))
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hB

end Elliptic
end Analysis
end DifferentialGeometry

end
