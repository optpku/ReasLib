/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.UniformBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.MetricComparisonEndomorphism
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.SlotExtension.IteratedInsertion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CometricSlotPairing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Pairing.SlotTransport
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

/-! # Principal energy of a perturbed metric

The divergence form and its first derivative error determine a single
top-order form for covariant tensors of every rank. After n derivatives
the metric comparison acts in slot n, by iterated slot extension.
-/

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The signed metric comparison form on an extended derivative slot. -/
def metricSlotForm (q h : SmoothRiemannianMetric I M) (s n : ℕ)
    (A : SmoothCcTensor q 0 (s + 1 + n)) : ℝ :=
  -tensorL2Inner q 0 (s + 1 + n) A.toFun
    (ccOperatorFieldComp q 0 (s + 1 + n) (s + 1 + n)
      (slotExtendIter q (s + 1) (s + 1) n
        (slotInsertEndoCc q s (metricComparisonDifferenceEndomorphismField q h))) A).toFun

/-- The top-order part of the metric perturbation acting on covariant s-tensors. -/
def metricSlotPairing (q h : SmoothRiemannianMetric I M) (s n : ℕ)
    (U : SmoothCcTensor q 0 s) : ℝ :=
  metricSlotForm q h s n (iteratedCovGrad q 0 (s + 1) n (covGrad q 0 s U))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [I.Boundaryless] in
theorem metricSlotForm_le
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ)
    (s n : ℕ) (A : SmoothCcTensor q 0 (s + 1 + n)) :
    metricSlotForm q h s n A ≤ (δ / (1 - δ)) * ‖SmoothCcTensor.toL2 A‖ ^ 2 := by
  let B : SmoothCcTensor q 0 (s + 1 + n) :=
    ccOperatorFieldComp (I := I) (M := M) q 0 (s + 1 + n) (s + 1 + n)
      (slotExtendIter (I := I) (M := M) q (s + 1) (s + 1) n
        (slotInsertEndoCc (I := I) (M := M) q s
          (metricComparisonDifferenceEndomorphismField (I := I) q h))) A
  have hBsec (x : M) :
      B.toSection x = gInvDiffSlotAt (I := I) q h (s + 1 + n) ⟨n, by omega⟩ x
        (A.toSection x) := by
    apply tensorRSSpace_ext 0 (s + 1 + n) x
    intro d
    dsimp only [B]
    rw [app_slotExt_apply (I := I) (M := M)]
    rfl
  have hBfun : (fun x ↦ -TensorRSSpace.toModel
      (gInvDiffSlotAt q h (s + 1 + n) ⟨n, by omega⟩ x (A.toSection x))) = (-B).toFun := by
    rw [← zero_sub B, SmoothCcTensor.toFun_sub, SmoothCcTensor.toFun_zero, zero_sub]
    funext x
    rw [Pi.neg_apply, SmoothCcTensor.toFun_apply, hBsec]
  have h := negSlotAtL2_le q h k htie hδ_lt hδ_nn hδ (s + 1 + n) ⟨n, by omega⟩
    (fun x ↦ A.toSection x)
    (by
      simp_rw [show ∀ x, -TensorRSSpace.toModel
        (gInvDiffSlotAt q h (s + 1 + n) ⟨n, by omega⟩ x (A.toSection x)) =
          (-B).toFun x from fun x => congrFun hBfun x]
      exact SmoothCcTensor.integrable_inner_cross A (-B))
    (SmoothCcTensor.integrable_inner_cross A A)
  rw [hBfun] at h
  change tensorL2Inner q 0 (s + 1 + n) A.toFun (-B).toFun ≤
    _ * tensorL2Inner q 0 (s + 1 + n) A.toFun A.toFun at h
  rw [← SmoothCcTensor.inner_def, inner_neg_right, ← SmoothCcTensor.inner_def,
    real_inner_self_eq_norm_sq] at h
  rw [SmoothCcTensor.norm_toL2]
  exact h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem metricSlotPairing_le
    (q h : SmoothRiemannianMetric I M)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) q k δ)
    (s n : ℕ) (U : SmoothCcTensor q 0 s) :
    metricSlotPairing q h s n U ≤
      (δ / (1 - δ)) * ‖SmoothCcTensor.toL2 (iteratedCovGrad q 0 s (n + 1) U)‖ ^ 2 := by
  refine le_trans (metricSlotForm_le q h k htie hδ_lt hδ_nn hδ s n _) (le_of_eq ?_)
  have hn := norm_iteratedCovGrad_comp q 0 s 1 n U
  rw [Nat.add_comm 1 n] at hn
  rw [SmoothCcTensor.norm_toL2, SmoothCcTensor.norm_toL2, ← hn]
  rfl

/-- Divergence form with principal coefficient given by metric comparison and
a first-order coefficient Φ. -/
def HasMetricDivergenceForm (q h : SmoothRiemannianMetric I M) (s : ℕ)
    (T : SmoothCcTensor q 0 s → SmoothCcTensor q 0 s)
    (Φ : SmoothCcTensor q (s + 1) s) : Prop :=
  ∀ X U : SmoothCcTensor q 0 s,
      tensorL2Inner q 0 s X.toFun (T U).toFun =
        -tensorL2Inner q 0 (s + 1) (covGrad q 0 s X).toFun
          (operatorFieldApply q (s + 1) (s + 1)
            (slotInsertEndoCc q s (metricComparisonDifferenceEndomorphismField q h))
            (covGrad q 0 s U)).toFun -
        tensorL2Inner q 0 s X.toFun
          (operatorFieldApply q (s + 1) s Φ (covGrad q 0 s U)).toFun

/-- Uniform coefficient bounds give a single remainder estimate for the family. -/
theorem metricSlotPairing_commutator (q : SmoothRiemannianMetric I M) (s n : ℕ)
    {α : Type*} (h : α → SmoothRiemannianMetric I M) (K : Set α)
    (T : α → SmoothCcTensor q 0 s → SmoothCcTensor q 0 s)
    (Φ : α → SmoothCcTensor q (s + 1) s)
    (hsplit : ∀ t ∈ K, HasMetricDivergenceForm q (h t) s (T t) (Φ t))
    (B F : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) (hF : ∀ i, 0 ≤ F i)
    (hb : ∀ i t, t ∈ K → ∀ x : M, riemannianFiberNormSq q (s + 1) (s + 1 + i) x
      ((iteratedCovGrad q (s + 1) (s + 1) i
        (slotInsertEndoCc q s (metricComparisonDifferenceEndomorphismField q (h t)))).toSection x) ≤ B i)
    (hf : ∀ i t, t ∈ K → ∀ x : M, riemannianFiberNormSq q (s + 1) (s + i) x
      ((iteratedCovGrad q (s + 1) s i (Φ t)).toSection x) ≤ F i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ U : SmoothCcTensor q 0 s,
      |tensorL2Inner q 0 s (oneMinusConnLapSmoothIter q 0 s n U).toFun (T t U).toFun -
        metricSlotPairing q (h t) s n U| ≤ C *
          ((∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad q 0 s j U‖) *
            (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad q 0 s j U‖)) := by
  obtain ⟨C, hC, htrans⟩ := slot_iterL_uniform q s n
    (fun t => slotInsertEndoCc q s (metricComparisonDifferenceEndomorphismField q (h t)))
    K B hB hb
  obtain ⟨G, hG, hg⟩ := app_jet_of_bdd q (s + 1) s Φ K F hF hf
  obtain ⟨D, hD, hder⟩ := iterL_pair_jet_of q s n Φ K G hG hg
  refine ⟨C + D, add_nonneg hC hD, fun t ht U => ?_⟩
  have hslot := htrans t ht U
  simp only [operatorFieldComposition_zero_eq_operatorFieldApply] at hslot
  rw [hsplit t ht _ U, metricSlotPairing, metricSlotForm, add_mul,
    show ∀ a b c : ℝ, -a - b - -c = -(a - c) - b by intros; ring]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_neg]
  simpa only [operatorFieldComposition_zero_eq_operatorFieldApply] using add_le_add hslot (hder t ht U)

/-- The principal energy bound, uniform in the section and valid for every rank. -/
theorem metricSlot_energy_le (q h : SmoothRiemannianMetric I M) (s n : ℕ)
    (T : SmoothCcTensor q 0 s → SmoothCcTensor q 0 s)
    (Φ : SmoothCcTensor q (s + 1) s)
    (hsplit : HasMetricDivergenceForm q h s T Φ)
    (k : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      h.inner y v w = q.inner y v w + k y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ) (hδ : metricCauchySchwarzBound q k δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : SmoothCcTensor q 0 s,
      tensorL2Inner q 0 s (oneMinusConnLapSmoothIter q 0 s n U).toFun (T U).toFun ≤
        (δ / (1 - δ)) * ‖SmoothCcTensor.toL2 (iteratedCovGrad q 0 s (n + 1) U)‖ ^ 2 +
          C * ((∑ j ∈ Finset.range (n + 1), ‖iteratedCovGrad q 0 s j U‖) *
            (∑ j ∈ Finset.range (n + 2), ‖iteratedCovGrad q 0 s j U‖)) := by
  obtain ⟨B, hB, hb⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_bound q (s + 1) (s + 1)
    (slotInsertEndoCc q s (metricComparisonDifferenceEndomorphismField q h))
  obtain ⟨F, hF, hf⟩ := exists_riemannianFiberNormSq_iteratedCovGrad_bound q (s + 1) s Φ
  obtain ⟨C, hC, hcomm⟩ := metricSlotPairing_commutator q s n
    (fun _ : Unit => h) Set.univ (fun _ => T) (fun _ => Φ) (fun _ _ => hsplit)
    B F hB hF (fun i _ _ => hb i) (fun i _ _ => hf i)
  refine ⟨C, hC, fun U => ?_⟩
  have h₁ := (le_abs_self _).trans (hcomm () (Set.mem_univ ()) U)
  have h₂ := metricSlotPairing_le q h k htie hδ_lt hδ_nn hδ s n U
  exact (sub_le_iff_le_add'.mp h₁).trans (add_le_add_left h₂ _)

end DifferentialGeometry.Analysis.Spectral

end
