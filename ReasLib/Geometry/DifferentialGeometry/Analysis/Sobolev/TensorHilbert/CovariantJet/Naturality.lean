/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.SymmetricRaiseEndomorphism
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.CovariantOrderCoefficient.SlotIdentities
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricSlotCoefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Algebra.CoefficientReindexing
import Mathlib.Algebra.Order.GroupWithZero.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RecoveryEndomorphismJetBounds

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)

noncomputable section

open Bundle Manifold MeasureTheory DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc)

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem iteratedCovGrad_slotExtend_norm_sq_le
    (g : SmoothRiemannianMetric I M) (r s i : ℕ)
    (Φ : SmoothCcTensor g r s) :
    ‖iteratedCovGrad (I := I) g (r + 1) (s + 1) i
        (slotExtend (I := I) (M := M) g r s Φ)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) *
        ‖iteratedCovGrad (I := I) g r s i Φ‖ ^ 2 := by
  exact norm_sq_le_of_riemannianFiberNormSq_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le g r s Φ i)

theorem covariantJetNormSq_slotExtend_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) {m : ℕ}
    (Φ : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m
        (slotExtend (I := I) (M := M) g r s Φ) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g m Φ := by
  exact covariantJetNormSq_le_mul_of_norm_sq_le g _ _ m fun i _ =>
    iteratedCovGrad_slotExtend_norm_sq_le g r s i Φ

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_slotExtendIter_le
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (F : SmoothCcTensor g r s)
    (i : ℕ) (x : M) :
    riemannianFiberNormSq g (r + k) (s + k + i) x
        ((iteratedCovGrad g (r + k) (s + k) i (slotExtendIter g r s k F)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ k * riemannianFiberNormSq g r (s + i) x
        ((iteratedCovGrad g r s i F).toSection x) := by
  induction k with
  | zero => simp [slotExtendIter]
  | succ k ih =>
    rw [slotExtendIter, pow_succ' (Module.finrank ℝ E : ℝ) k, mul_assoc]
    exact (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le g (r + k) (s + k) _ i x).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

/-- Each extension costs a single factor of the dimension in the squared
norm, independently of the derivative order. -/
theorem iteratedCovGrad_slotExtendIter_norm_sq_le
    (g : SmoothRiemannianMetric I M) (r s k i : ℕ) (F : SmoothCcTensor g r s) :
    ‖iteratedCovGrad g (r + k) (s + k) i (slotExtendIter g r s k F)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ k * ‖iteratedCovGrad g r s i F‖ ^ 2 := by
  exact norm_sq_le_of_riemannianFiberNormSq_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_slotExtendIter_le g r s k F i)

theorem covariantJetNormSq_slotExtendIter_le
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) {m : ℕ} (F : SmoothCcTensor g r s) :
    covariantJetNormSq g m (slotExtendIter g r s k F) ≤
      (Module.finrank ℝ E : ℝ) ^ k * covariantJetNormSq g m F :=
  covariantJetNormSq_le_mul_of_norm_sq_le g _ _ m fun i _ =>
    iteratedCovGrad_slotExtendIter_norm_sq_le g r s k i F

theorem covariantJetNormSq_slotExtendIter_le_sq
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) {m : ℕ} (F : SmoothCcTensor g r s)
    (A : ℝ) (hF : covariantJetNormSq g m F ≤ A ^ 2) :
    covariantJetNormSq g m (slotExtendIter g r s k F) ≤
      (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ k) * A) ^ 2 := by
  have hn : 0 ≤ (Module.finrank ℝ E : ℝ) ^ k := by positivity
  rw [mul_pow, Real.sq_sqrt hn]
  exact (covariantJetNormSq_slotExtendIter_le g r s k F).trans
    (mul_le_mul_of_nonneg_left hF hn)

theorem slotExtendIter_fiber_and_jet_bounds
    (g : SmoothRiemannianMetric I M) (r s k : ℕ) (T : SmoothCcTensor g r s)
    (Λ : ℝ) (F : ℕ → ℝ) (m : ℕ)
    (h0 : ∀ x : M, riemannianFiberNormSq g r s x (T.toSection x) ≤ Λ)
    (hF : ∀ i ≤ m, covariantJetNormSq g i T ≤ F i) :
    (∀ x : M, riemannianFiberNormSq g (r + k) (s + k) x
        ((slotExtendIter g r s k T).toSection x) ≤ (Module.finrank ℝ E : ℝ) ^ k * Λ) ∧
    ∀ i ≤ m, covariantJetNormSq g i (slotExtendIter g r s k T) ≤
      (Module.finrank ℝ E : ℝ) ^ k * F i := by
  have hk : 0 ≤ (Module.finrank ℝ E : ℝ) ^ k := by positivity
  constructor
  · intro x
    have h := riemannianFiberNormSq_iteratedCovGrad_slotExtendIter_le g r s k T 0 x
    simp only [iteratedCovGrad_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (h0 x) hk)
  intro i hi
  exact (covariantJetNormSq_slotExtendIter_le g r s k T).trans
    (mul_le_mul_of_nonneg_left (hF i hi) hk)

theorem covariantJetNormSq_slotInsertEndoCc_add_le
    (g : SmoothRiemannianMetric I M) (s k m : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq g m (slotInsertEndoCc g (s + k) Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ k * covariantJetNormSq g m (slotInsertEndoCc g s Λ) :=
  covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_add_le g s k Λ) m

theorem iteratedCovGrad_slotInsertEndoCc_normSq_le
    (g : SmoothRiemannianMetric I M) (s i : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    ‖iteratedCovGrad (I := I) g (s + 1) (s + 1) i
        (slotInsertEndoCc (I := I) (M := M) g s Λ)‖ ^ 2 ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        ‖iteratedCovGrad (I := I) g 1 1 i
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ)‖ ^ 2 := by
  exact norm_sq_le_of_riemannianFiberNormSq_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_slotInsertEndoCc_le_endo g s Λ i)

theorem covariantJetNormSq_slotInsertEndoCc_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ)
    (Λ : ContMDiffSection I (E →L[ℝ] E) ∞
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :
    covariantJetNormSq (I := I) (M := M) g m
        (slotInsertEndoCc (I := I) (M := M) g s Λ) ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        covariantJetNormSq (I := I) (M := M) g m
          (slotInsertEndoCc (I := I) (M := M) g 0 Λ) := by
  exact covariantJetNormSq_le_mul_of_norm_sq_le g _ _ m fun i _ =>
    iteratedCovGrad_slotInsertEndoCc_normSq_le g s i Λ

theorem covariantJetNormSq_reindexCoefficientInputSlots
    (g : SmoothRiemannianMetric I M) {r s m : ℕ}
    (R : SmoothCcTensor g r s) (σ : Equiv.Perm (Fin r)) :
    covariantJetNormSq (I := I) (M := M) g m
        (reindexCoefficientInputSlots (I := I) (M := M) g r s R σ) =
      covariantJetNormSq (I := I) (M := M) g m R := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      (I := I) (M := M) g r s R σ q x

omit [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem reindexCoefficientInputSlots_sub
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A B : SmoothCcTensor g r s) (σ : Equiv.Perm (Fin r)) :
    reindexCoefficientInputSlots (I := I) (M := M) g r s (A - B) σ =
      reindexCoefficientInputSlots (I := I) (M := M) g r s A σ -
        reindexCoefficientInputSlots (I := I) (M := M) g r s B σ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    reindexCoefficientInputSlots_toSection, reindexCoefficientInputSlots_toSection,
    reindexCoefficientInputSlots_toSection,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  apply ContinuousLinearMap.ext
  intro D
  rw [sub_apply, reindexCoefficientInputSlotsFiber_apply,
    reindexCoefficientInputSlotsFiber_apply, reindexCoefficientInputSlotsFiber_apply,
    sub_apply]

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) (i : ℕ) (x : M) :
    riemannianFiberNormSq g r (s + i) x
        ((iteratedCovGrad g r s i (rsDomDomCongrSection g r s σ S)).toSection x) =
      riemannianFiberNormSq g r (s + i) x ((iteratedCovGrad g r s i S).toSection x) :=
  riemannianFiberNormSq_iteratedCovGrad_rs_eq_of_section_domDomCongr
    g r s σ S (rsDomDomCongrSection g r s σ S)
    (fun y d => by rw [rsDomDomCongrSection_toSection, toModel_rsDomDomCongr_apply]) i x

theorem iteratedCovGrad_rsDomDomCongrSection_norm_sq
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g r s i
        (rsDomDomCongrSection (I := I) (M := M) g r s σ S)‖ ^ 2 =
      ‖iteratedCovGrad (I := I) g r s i S‖ ^ 2 := by
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection g σ S i x

theorem covariantJetNormSq_rsDomDomCongrSection
    (g : SmoothRiemannianMetric I M) {r s m : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g r s) :
    covariantJetNormSq (I := I) (M := M) g m
        (rsDomDomCongrSection (I := I) (M := M) g r s σ S) =
      covariantJetNormSq (I := I) (M := M) g m S := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro i _
  exact iteratedCovGrad_rsDomDomCongrSection_norm_sq
    (I := I) (M := M) g σ S i

/-- Add identity slots to a tensor and permute its covariant entries. -/
def permutedSlotExtension (g : SmoothRiemannianMetric I M) (r s k : ℕ)
    (σ : Equiv.Perm (Fin (s + k))) (A : SmoothCcTensor g r s) :
    SmoothCcTensor g (r + k) (s + k) :=
  rsDomDomCongrSection g (r + k) (s + k) σ (slotExtendIter g r s k A)

omit [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem permutedSlotExtension_sub (g : SmoothRiemannianMetric I M) (r s k : ℕ)
    (σ : Equiv.Perm (Fin (s + k))) (A B : SmoothCcTensor g r s) :
    permutedSlotExtension g r s k σ (A - B) =
      permutedSlotExtension g r s k σ A - permutedSlotExtension g r s k σ B := by
  unfold permutedSlotExtension
  rw [DifferentialGeometry.Analysis.Spectral.slotExtendIter_sub, rsDomDomCongr_sub]

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_permutedSlotExtension_le
    (g : SmoothRiemannianMetric I M) (r s k : ℕ)
    (σ : Equiv.Perm (Fin (s + k))) (A : SmoothCcTensor g r s) (i : ℕ) (x : M) :
    riemannianFiberNormSq g (r + k) (s + k + i) x
        ((iteratedCovGrad g (r + k) (s + k) i
          (permutedSlotExtension g r s k σ A)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ k * riemannianFiberNormSq g r (s + i) x
        ((iteratedCovGrad g r s i A).toSection x) := by
  rw [permutedSlotExtension, riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection]
  exact riemannianFiberNormSq_iteratedCovGrad_slotExtendIter_le g r s k A i x

theorem covariantJetNormSq_permutedSlotExtension_le
    (g : SmoothRiemannianMetric I M) (r s k m : ℕ)
    (σ : Equiv.Perm (Fin (s + k))) (A : SmoothCcTensor g r s) :
    covariantJetNormSq g m (permutedSlotExtension g r s k σ A) ≤
      (Module.finrank ℝ E : ℝ) ^ k * covariantJetNormSq g m A := by
  rw [permutedSlotExtension, covariantJetNormSq_rsDomDomCongrSection]
  exact covariantJetNormSq_slotExtendIter_le g r s k A

theorem covariantJetNormSq_domDomCongrSection
    (g : SmoothRiemannianMetric I M) {s m : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g 0 s) :
    covariantJetNormSq (I := I) (M := M) g m
        (domDomCongrSection (I := I) g σ S) =
      covariantJetNormSq (I := I) (M := M) g m S := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  rw [SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs,
    SmoothCcTensor.norm_def,
    tensorL2Norm_sq_toFun_eq_integral_riemannianFiberNormSq_rs]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection
      (I := I) (M := M) g σ S q x

omit [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] in
theorem domDomCongrSection_sub
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (A B : SmoothCcTensor g 0 s) :
    domDomCongrSection (I := I) g σ (A - B) =
      domDomCongrSection (I := I) g σ A -
        domDomCongrSection (I := I) g σ B := by
  apply smoothCcTensor_ext_of_unitModel (I := I) (M := M) g
  intro x
  have hsub : ∀ (P Q : SmoothCcTensor g 0 s),
      unitModel (I := I) (M := M) g s (P - Q) x =
        unitModel (I := I) (M := M) g s P x -
          unitModel (I := I) (M := M) g s Q x := by
    intro P Q
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_sub]
    rfl
  rw [domDomCongrSection_unitModel, hsub A B]
  rw [hsub
    (domDomCongrSection (I := I) g σ A)
    (domDomCongrSection (I := I) g σ B)]
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel]
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [sub_apply,
    ContinuousMultilinearMap.domDomCongr_apply]

theorem covariantJetNormSq_bilinearSlotInsertionCoefficient_succ_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) {m : ℕ}
    (A : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ]
        (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    covariantJetNormSq (I := I) (M := M) g m
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g (s + 1) A) ≤
      (Module.finrank ℝ E : ℝ) *
        covariantJetNormSq (I := I) (M := M) g m
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g s A) := by
  rw [termSlotEndoCc_succ (I := I) (M := M) g s A,
    covariantJetNormSq_reindexCoefficientInputSlots,
    covariantJetNormSq_rsDomDomCongrSection]
  exact covariantJetNormSq_slotExtend_le
    (I := I) (M := M) g (s + 1) (s + 1 + 1) _

/-- Repeated insertion costs at most one factor of the dimension per slot,
independently of the order of the covariant jet. -/
theorem covariantJetNormSq_bilinearSlotInsertionCoefficient_le
    (g : SmoothRiemannianMetric I M) (s : ℕ) {m : ℕ}
    (A : ContMDiffSection I (E →L[ℝ] (E →L[ℝ] E)) ∞
      (fun x : M => TangentSpace I x →L[ℝ]
        (TangentSpace I x →L[ℝ] TangentSpace I x))) :
    covariantJetNormSq (I := I) (M := M) g m
        (bilinearSlotInsertionCoefficient (I := I) (M := M) g s A) ≤
      (Module.finrank ℝ E : ℝ) ^ s *
        covariantJetNormSq (I := I) (M := M) g m
          (bilinearSlotInsertionCoefficient (I := I) (M := M) g 0 A) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc]
    exact (covariantJetNormSq_bilinearSlotInsertionCoefficient_succ_le g s A).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

theorem covariantJetNormSq_tensorSymmetrization_le
    (g : SmoothRiemannianMetric I M) (m : ℕ) (D : SmoothCcTensor g 0 2) :
    covariantJetNormSq g m (ccTensor02Symm g D) ≤ covariantJetNormSq g m D :=
  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (Spectral.norm_iteratedCovGrad_tensorSymmetrization_le g D i) 2

end DifferentialGeometry.Analysis.Sobolev

section

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.Integral.L2 (SmoothCcTensor)
open DifferentialGeometry.Analysis.Sobolev
  (iteratedCovGrad norm_sq_eq_integral_riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
  (cometricRaiseSlot0Field riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

lemma norm_iteratedCovGrad_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g₀ 0 (s + 2)) (i : ℕ) :
    ‖iteratedCovGrad (I := I) g₀ 1 (s + 1) i
        (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W)‖ =
      ‖iteratedCovGrad (I := I) g₀ 0 (s + 2) i W‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_integral_riemannianFiberNormSq, norm_sq_eq_integral_riemannianFiberNormSq]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ s W i x

end DifferentialGeometry.Integral.Connection

end

section

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Integral.L2 (SmoothCcTensor)
open DifferentialGeometry.Integral.Connection (norm_iteratedCovGrad_cometricRaiseSlot0Field_eq)
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection (slotInsertEndoCc)

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

theorem covariantJetNormSq_cometricRaiseSlot0Field
    (g : SmoothRiemannianMetric I M) (s m : ℕ)
    (W : SmoothCcTensor g 0 (s + 2)) :
    covariantJetNormSq (I := I) (M := M) g m
        (cometricRaiseSlot0Field (I := I) (M := M) g s W) =
      covariantJetNormSq (I := I) (M := M) g m W := by
  unfold covariantJetNormSq
  apply Finset.sum_congr rfl
  intro q _
  rw [norm_iteratedCovGrad_cometricRaiseSlot0Field_eq
    (I := I) (M := M) g s W q]

/-- Inserting the raised symmetric part in an arbitrary slot is bounded
on the full jet, even for nonsymmetric input. -/
theorem covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (D : SmoothCcTensor g 0 2) :
    covariantJetNormSq g m (slotInsertEndoCc g s (symmRaiseEndo g D)) ≤
      (Module.finrank ℝ E : ℝ) ^ s * covariantJetNormSq g m D := by
  refine (covariantJetNormSq_slotInsertEndoCc_le g s m (symmRaiseEndo g D)).trans ?_
  rw [insert_symmRaise_eq, covariantJetNormSq_cometricRaiseSlot0Field,
    covariantJetNormSq_domDomCongrSection]
  exact mul_le_mul_of_nonneg_left (covariantJetNormSq_tensorSymmetrization_le g m D) (by positivity)

theorem covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le_sq
    (g : SmoothRiemannianMetric I M) (s m : ℕ) (D : SmoothCcTensor g 0 2) {B : ℝ}
    (hD : covariantJetNormSq g m D ≤ B ^ 2) :
    covariantJetNormSq g m (slotInsertEndoCc g s (symmRaiseEndo g D)) ≤
      (Real.sqrt ((Module.finrank ℝ E : ℝ) ^ s) * B) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le g s m D).trans
    (mul_le_mul_of_nonneg_left hD (by positivity))

end DifferentialGeometry.Analysis.Sobolev

end
