/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.Coefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.TraceComposition
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients

/-! # First-order coefficients in the Ricci connection difference

A four-slot trace combines with a five-term kernel. Both are linear
combinations of permutations, so their derivative bounds are independent
of the derivative order. -/

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_neg riemannianFiberNormSq_smul
    riemannianFiberNormSq_sum_le_card_mul)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Four input permutations with the signs and factor from Ricci contraction. -/
def ricciFourTraceCombination (g : SmoothRiemannianMetric I M) {s : ℕ}
    (F : SmoothCcTensor g 4 s) : SmoothCcTensor g 4 s :=
  ((1 : ℝ) / 2) • (reindexCoefficientInputSlots g 4 s F perm40231 +
    reindexCoefficientInputSlots g 4 s F perm40321 - F -
    reindexCoefficientInputSlots g 4 s F perm42301)

omit [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem ricciFourTraceCombination_sub (g : SmoothRiemannianMetric I M) {s : ℕ}
    (F G : SmoothCcTensor g 4 s) :
    ricciFourTraceCombination g (F - G) =
      ricciFourTraceCombination g F - ricciFourTraceCombination g G := by
  simp only [ricciFourTraceCombination, reindexCoefficientInputSlots_sub, smul_sub]
  module

def ricciCometricFourTraceCastG0 (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 4 2 :=
  ricciFourTraceCombination g₀ (pureTrace g₀ g₁ 2)

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem connectionDifferenceContrInsertionFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 4 I z) x
        (show Tensor0SBundle.TensorRSSpace 3 4 I x from
          connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (φ := fun x : M => connContrCLM (I := I) 2 1 x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
  intro Y
  have h := connContrCLM_field_contMDiff (I := I) 2 1
    (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
    (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
    (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x t) rfl

def connectionDifferenceContravariantInsertionField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 4 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 3 4 I x from
          connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
      contMDiff_toFun := connectionDifferenceContrInsertionFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem connectionDifferenceContravariantInsertionField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 3 4 I x from
        connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

/-- The five signed permutations contributing to the first-order Ricci
kernel, acting on a general insertion coefficient. -/
def ricciOrderOneKernel (g : SmoothRiemannianMetric I M)
    (Q : SmoothCcTensor g 3 4) : SmoothCcTensor g 3 4 :=
  -(reindexCoefficientInputSlots g 3 4 (ccOperatorFieldComp g 3 4 4 (permCoeff g perm40312) Q) perm3102
    + reindexCoefficientInputSlots g 3 4 (ccOperatorFieldComp g 3 4 4 (permCoeff g perm40213) Q) perm3120
    + ccOperatorFieldComp g 3 4 4 (permCoeff g perm42301) Q
    + reindexCoefficientInputSlots g 3 4 (ccOperatorFieldComp g 3 4 4 (permCoeff g perm41302) Q) perm3102
    + reindexCoefficientInputSlots g 3 4 (ccOperatorFieldComp g 3 4 4 (permCoeff g perm41203) Q) perm3120)

def linearizedRicciConnectionDifferenceOrder1KernelField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 4 :=
  ricciOrderOneKernel g₀ (connectionDifferenceContravariantInsertionField g₀ g₁)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem ricciCometricFourTraceCastG0_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciCometricFourTraceCastG0 (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 4 2 I x from
        ricciCometricFourTraceCLM (I := I) g₁ x) := rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder1KernelField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 3 4 I x from
        linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder1CoeffField_eq_ccOperatorFieldComp
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁ =
      ccOperatorFieldComp (I := I) (M := M) g₀ 3 4 2
        (ricciCometricFourTraceCastG0 (I := I) g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder1KernelField (I := I) g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rfl

omit [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private theorem fiberNormSq_half_add_sub_le (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (a b c d : TensorRSSpace r s I x) {K : ℝ}
    (ha : riemannianFiberNormSq g r s x a = K) (hb : riemannianFiberNormSq g r s x b = K)
    (hc : riemannianFiberNormSq g r s x c = K) (hd : riemannianFiberNormSq g r s x d = K) :
    riemannianFiberNormSq g r s x (((1 : ℝ) / 2) • (a + b - c - d)) ≤ 4 * K := by
  rw [riemannianFiberNormSq_smul, sub_eq_add_neg, sub_eq_add_neg]
  have h := riemannianFiberNormSq_sum_le_card_mul g r s x
    Finset.univ (![a, b, -c, -d] : Fin 4 → TensorRSSpace r s I x)
  simp [Fin.sum_univ_succ, ← add_assoc, riemannianFiberNormSq_neg, ha, hb, hc, hd] at h
  linarith only [h]

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_ricciFourTraceCombination_le
    (g : SmoothRiemannianMetric I M) {s : ℕ} (F : SmoothCcTensor g 4 s) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 4 (s + i) x
        ((iteratedCovGrad g 4 s i (ricciFourTraceCombination g F)).toSection x) ≤
      4 * riemannianFiberNormSq g 4 (s + i) x ((iteratedCovGrad g 4 s i F).toSection x) := by
  simp only [ricciFourTraceCombination, iteratedCovGrad_smul, iteratedCovGrad_sub, iteratedCovGrad_add,
    SmoothCcTensor.toSection_smul, SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub,
    ContMDiffSection.coe_smul, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
  apply fiberNormSq_half_add_sub_le
  all_goals first | rfl | simp only [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq]

theorem norm_sq_iteratedCovGrad_ricciFourTraceCombination_le
    (g : SmoothRiemannianMetric I M) {s : ℕ} (F : SmoothCcTensor g 4 s) (i : ℕ) :
    ‖iteratedCovGrad g 4 s i (ricciFourTraceCombination g F)‖ ^ 2 ≤
      4 * ‖iteratedCovGrad g 4 s i F‖ ^ 2 :=
  norm_sq_le_of_riemannianFiberNormSq_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_ricciFourTraceCombination_le g F i)

theorem covariantJetNormSq_ricciFourTraceCombination_le
    (g : SmoothRiemannianMetric I M) (m : ℕ) {s : ℕ} (F : SmoothCcTensor g 4 s) :
    covariantJetNormSq g m (ricciFourTraceCombination g F) ≤ 4 * covariantJetNormSq g m F :=
  covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_ricciFourTraceCombination_le g F) m

omit [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem ricciOrderOneKernel_sub (g : SmoothRiemannianMetric I M) (A B : SmoothCcTensor g 3 4) :
    ricciOrderOneKernel g (A - B) = ricciOrderOneKernel g A - ricciOrderOneKernel g B := by
  simp only [ricciOrderOneKernel, operatorFieldComposition_sub_right, reindexCoefficientInputSlots_sub]
  module

omit [SigmaCompactSpace M] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private theorem fiberNormSq_neg_add_five_le (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (a b c d e : TensorRSSpace r s I x) {K : ℝ}
    (ha : riemannianFiberNormSq g r s x a = K) (hb : riemannianFiberNormSq g r s x b = K)
    (hc : riemannianFiberNormSq g r s x c = K) (hd : riemannianFiberNormSq g r s x d = K)
    (he : riemannianFiberNormSq g r s x e = K) :
    riemannianFiberNormSq g r s x (-(a + b + c + d + e)) ≤ 25 * K := by
  rw [riemannianFiberNormSq_neg]
  have h := riemannianFiberNormSq_sum_le_card_mul g r s x
    Finset.univ (![a, b, c, d, e] : Fin 5 → TensorRSSpace r s I x)
  simp [Fin.sum_univ_succ, ← add_assoc, ha, hb, hc, hd, he] at h
  linarith only [h]

omit [SigmaCompactSpace M] in
/-- Cauchy–Schwarz costs one factor of five and the sum of the five
isometric copies costs a second factor of five, uniformly in the order. -/
theorem riemannianFiberNormSq_iteratedCovGrad_ricciOrderOneKernel_le
    (g : SmoothRiemannianMetric I M) (Q : SmoothCcTensor g 3 4) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 3 (4 + i) x
        ((iteratedCovGrad g 3 4 i (ricciOrderOneKernel g Q)).toSection x) ≤
      25 * riemannianFiberNormSq g 3 (4 + i) x ((iteratedCovGrad g 3 4 i Q).toSection x) := by
  simp only [ricciOrderOneKernel, operatorFieldComposition_permCoeff_left, iteratedCovGrad_neg,
    iteratedCovGrad_add, SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_neg,
    ContMDiffSection.coe_add, ContMDiffSection.coe_neg, Pi.add_apply, Pi.neg_apply]
  apply fiberNormSq_neg_add_five_le
  all_goals simp only [riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq,
    riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection_eq]

theorem norm_sq_iteratedCovGrad_ricciOrderOneKernel_le (g : SmoothRiemannianMetric I M)
    (Q : SmoothCcTensor g 3 4) (i : ℕ) :
    ‖iteratedCovGrad g 3 4 i (ricciOrderOneKernel g Q)‖ ^ 2 ≤
      25 * ‖iteratedCovGrad g 3 4 i Q‖ ^ 2 :=
  norm_sq_le_of_riemannianFiberNormSq_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_ricciOrderOneKernel_le g Q i)

theorem covariantJetNormSq_ricciOrderOneKernel_le (g : SmoothRiemannianMetric I M)
    (Q : SmoothCcTensor g 3 4) (m : ℕ) :
    covariantJetNormSq g m (ricciOrderOneKernel g Q) ≤ 25 * covariantJetNormSq g m Q :=
  covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _
    (riemannianFiberNormSq_iteratedCovGrad_ricciOrderOneKernel_le g Q) m

def connectionDifferenceContrInsertionReindexPerm : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceContravariantInsertionField (I := I) g₀ g₁ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
        (slotExtend (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        connectionDifferenceContrInsertionReindexPerm := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 3 4 x (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun u => ?_)
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
    rw [show ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceContravariantInsertionField (I := I) g₀ g₁).toSection x) D) =
        connContrCLM (I := I) 2 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D from rfl]
    exact connContr21_insert (I := I) (M := M) g₁ g₀ x D u
  have hR : Tensor0SSpace.toModel
      ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceContrInsertionReindexPerm).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
    set D' : Tensor0SSpace 3 I x := Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr connectionDifferenceContrInsertionReindexPerm
        (Tensor0SSpace.toModel D)) with hD'_def
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have h1 : ((show Tensor0SSpace 3 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 3 4
          (slotExtend (I := I) (M := M) g₀ 2 3
            (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          connectionDifferenceContrInsertionReindexPerm).toSection x) D) =
        slotExtendPointwise (I := I) (M := M) 2 3 x
          (slotExtendPointwise (I := I) (M := M) 1 2 x
            (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
              (connectionDifferenceSection (I := I) g₁ g₀).toSection x)) D' := by
      rw [hD'_def]
      exact reindexCoefficientInputSlotsFiber_apply (I := I) 3 4 connectionDifferenceContrInsertionReindexPerm x _ D
    rw [h1]
    conv_lhs => rw [show u = Fin.cons (u 0) (Matrix.vecTail u) from (Fin.cons_self_tail u).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 2 3 x
      (slotExtendPointwise (I := I) (M := M) 1 2 x
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)) D' (u 0) (Matrix.vecTail u)]
    conv_lhs => rw [show Matrix.vecTail u = Fin.cons (Matrix.vecTail u 0)
      (Matrix.vecTail (Matrix.vecTail u)) from (Fin.cons_self_tail (Matrix.vecTail u)).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 1 2 x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
      (Matrix.vecTail u 0) (Matrix.vecTail (Matrix.vecTail u))]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
            (e.symm (Matrix.vecTail u 0))))
        (Matrix.vecTail (Matrix.vecTail u)) =
        Tensor0SSpace.toModel
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x)
            ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
            (e.symm (Matrix.vecTail u 0)))
          (fun _ : Fin 1 => ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)) from rfl]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 1)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 2 x) D' (e.symm (u 0)))
      (Matrix.vecTail u 0)
      (fun _ : Fin 1 => ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
        ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E))]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 2) D' (u 0)
      (Fin.cons (Matrix.vecTail u 0)
        (fun _ : Fin 1 => ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)))]
    rw [hD'_def, Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact hL.trans hR.symm

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContravariantInsertionField_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq g₀ 3 (4 + i) x
        ((iteratedCovGrad g₀ 3 4 i (connectionDifferenceContravariantInsertionField g₀ g₁)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * riemannianFiberNormSq g₀ 1 (2 + i) x
        ((iteratedCovGrad g₀ 1 2 i (connectionDifferenceSection g₁ g₀)).toSection x) := by
  rw [connectionDifferenceContravariantInsertionField_eq_reindex_slotExtend_two,
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq]
  exact riemannianFiberNormSq_iteratedCovGrad_slotExtendIter_le g₀ 1 2 2
    (connectionDifferenceSection g₁ g₀) i x

theorem covariantJetNormSq_connectionDifferenceContravariantInsertionField_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (m : ℕ) :
    covariantJetNormSq g₀ m (connectionDifferenceContravariantInsertionField g₀ g₁) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * covariantJetNormSq g₀ m (connectionDifferenceSection g₁ g₀) :=
  covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g₀ _ _
    (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContravariantInsertionField_le g₀ g₁) m

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
