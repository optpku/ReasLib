/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.OrderOne.Coefficients

/-! # Zeroth-order coefficients in the Ricci connection difference

The coefficient has a quadratic part with six contractions of the
connection difference and a linear part with two contractions of its
covariant derivative. The same two fields act on sections and enter
the pointwise derivative estimates.
-/

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq riemannianFiberNormSq_sum_le_card_mul riemannianFiberNormSq_neg
   sqrt_riemannianFiberNormSq_add_le sqrt_riemannianFiberNormSq_sub_le)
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

open DifferentialGeometry.Analysis.Sobolev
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

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContrInsertionInnerFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 3 I z) x
        (show Tensor0SBundle.TensorRSSpace 2 3 I x from
          connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (φ := fun x : M => connContrCLM (I := I) 1 1 x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
  intro Y
  have h := connContrCLM_field_contMDiff (I := I) 1 1
    (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
    (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
    (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z) x t) rfl

def connectionDifferenceContrInsertionInnerField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 3 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 3 I x from
          connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))
      contMDiff_toFun := connectionDifferenceContrInsertionInnerFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem connectionDifferenceContrInsertionInnerField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 3 I x from
        connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)) := rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
        (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
        perm210 := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 2 3 x (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun u => ?_)
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2))),
          u 0] := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (connectionDifferenceContrInsertionInnerField (I := I) g₀ g₁).toSection x) D) =
        connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D from rfl]
    exact connContr11_insert (I := I) (M := M) g₁ g₀ x D u
  have hR : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
          perm210).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2))),
          u 0] := by
    set D' : Tensor0SSpace 2 I x := Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr perm210
        (Tensor0SSpace.toModel D)) with hD'_def
    have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 3 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 3
          (slotExtend (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀))
          perm210).toSection x) D) =
        slotExtendPointwise (I := I) (M := M) 1 2 x
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
            (connectionDifferenceSection (I := I) g₁ g₀).toSection x) D' := by
      rw [hD'_def]
      exact reindexCoefficientInputSlotsFiber_apply (I := I) 2 3 perm210 x _ D
    rw [h1]
    conv_lhs => rw [show u = Fin.cons (u 0) (Matrix.vecTail u) from (Fin.cons_self_tail u).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 1 2 x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x) D' (u 0) (Matrix.vecTail u)]
    rw [show Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D'
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0))))
        (Matrix.vecTail u) =
        Tensor0SSpace.toModel
          ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D'
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
          (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2)))) from rfl]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
      (n := 1) D' (u 0)
      (fun _ : Fin 1 => tangentSpaceModelContinuousLinearEquiv (I := I) x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 1))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 2))))]
    rw [hD'_def, Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact hL.trans hR.symm

private lemma cDualBasis_eq_coord' (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : Fin (Module.finrank ℝ E)) :
    B.cDualBasis k = LinearMap.toContinuousLinearMap (B.coord k) := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  exact congrArg (fun L : E →ₗ[ℝ] ℝ => LinearMap.toContinuousLinearMap L)
    (congrFun (Module.Basis.coe_dualBasis B) k)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma rs13ContrVec_pairing (x : M) (B : Tensor0SBundle.TensorRSSpace 1 3 I x)
    (β : Tensor0SBundle.Tensor0SSpace 1 I x) (v : Fin 3 → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from B) β) v =
      Tensor0SSpace.toModel β
        (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x B v) := by
  classical
  have hci : ∀ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i)
          (rs13ContrVec (I := I) (M := M) x B v) =
        (Tensor0SBundle.TensorRSSpace.toModel B
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i))) v := by
    intro i
    rw [rs13ContrVec, cDualBasis_eq_coord' (Module.finBasis ℝ E) i]
    rw [map_sum]
    rw [show (∑ j : Fin (Module.finrank ℝ E),
        LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)
          (((Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))) v) • (Module.finBasis ℝ E) j)) =
        ∑ j : Fin (Module.finrank ℝ E),
          ((Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis j))) v) *
            ((Module.finBasis ℝ E).repr ((Module.finBasis ℝ E) j) i) from
      Finset.sum_congr rfl (fun j _ => by
        rw [map_smul]
        rfl)]
    rw [Finset.sum_congr rfl (fun j _ => by
      rw [Module.Basis.repr_self,
        show (Finsupp.single j (1 : ℝ)) i = if j = i then (1 : ℝ) else 0 from
          Finsupp.single_apply,
        mul_ite, mul_one, mul_zero])]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp [cDualBasis_eq_coord' (Module.finBasis ℝ E) i]
  have hexp : Tensor0SSpace.toModel β =
      ∑ i : Fin (Module.finrank ℝ E),
        (Tensor0SSpace.toModel β (Fin.cons ((Module.finBasis ℝ E) i) ![])) •
          Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i) := by
    refine ContinuousMultilinearMap.ext (fun w => ?_)
    rw [sum_apply]
    rw [Finset.sum_congr rfl (fun i _ => by
      rw [smul_apply, smul_eq_mul,
        Tensor0SBundle.model_covectorOfCLM_apply])]
    rw [sum_cons_cDual_collapse (I := I) (M := M) β ![] (w 0)]
    congr 1
    funext j
    fin_cases j
    rfl
  have hL0 : Tensor0SSpace.toModel
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from B) β) =
      Tensor0SBundle.TensorRSSpace.toModel B (Tensor0SSpace.toModel β) :=
    toModel_tensorRS_apply (I := I) 1 3 x B β
  have hRHS : Tensor0SSpace.toModel β
      (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x B v) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.toModel β (Fin.cons ((Module.finBasis ℝ E) i) ![]) *
          (Tensor0SBundle.TensorRSSpace.toModel B
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i))) v := by
    rw [show Tensor0SSpace.toModel β
        (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x B v) =
        Tensor0SSpace.toModel β
          (Fin.cons (rs13ContrVec (I := I) (M := M) x B v) ![]) from
      congrArg (fun w => Tensor0SSpace.toModel β w)
        (funext (fun j => by fin_cases j; rfl))]
    rw [← sum_cons_cDual_collapse (I := I) (M := M) β ![]
      (rs13ContrVec (I := I) (M := M) x B v)]
    exact Finset.sum_congr rfl (fun i _ => by rw [hci i])
  rw [hL0, hRHS]
  conv_lhs => rw [hexp]
  rw [map_sum, sum_apply]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [map_smul, smul_apply, smul_eq_mul])

omit [SigmaCompactSpace M] in
theorem connectionDifferenceGradContrInsertionFib_contMDiff (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 4 I z) x
        (show Tensor0SBundle.TensorRSSpace 2 4 I x from
          connContrCLM (I := I) 1 2 x
            ((covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z)
    (φ := fun x : M => connContrCLM (I := I) 1 2 x
      ((covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
  intro Y
  have h := connContrCLM_field_contMDiff (I := I) 1 2
    (fun x => (covGrad (I := I) (M := M) g₀ 1 2
      (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
    (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection.contMDiff
    (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x t) rfl

def connectionDifferenceGradContrInsertionField (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 4 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 4 I x from
          connContrCLM (I := I) 1 2 x
            ((covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))
      contMDiff_toFun := connectionDifferenceGradContrInsertionFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [SigmaCompactSpace M] in
@[simp] theorem connectionDifferenceGradContrInsertionField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 4 I x from
        connContrCLM (I := I) 1 2 x
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)) := rfl

omit [SigmaCompactSpace M] in
theorem connectionDifferenceGradContrInsertionField_eq_reindex_slotExtend
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    connectionDifferenceGradContrInsertionField (I := I) g₀ g₁ =
      reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
        (slotExtend (I := I) (M := M) g₀ 1 3
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
        perm210 := by
  classical
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  refine tensorRSSpace_ext 2 4 x (fun D => ?_)
  apply Tensor0SSpace.toModel_injective
  refine ContinuousMultilinearMap.ext (fun u => ?_)
  have hvec : Matrix.vecTail u = ![u 1, u 2, u 3] := by
    funext j
    fin_cases j <;> rfl
  have hL : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![rs13ContrVec (I := I) (M := M) x
          (show Tensor0SBundle.TensorRSSpace 1 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ![u 1, u 2, u 3], u 0] := by
    rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (connectionDifferenceGradContrInsertionField (I := I) g₀ g₁).toSection x) D) =
        connContrCLM (I := I) 1 2 x
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D from rfl]
    exact connContr12_insert (I := I) (M := M) x _ D u
  have hR : Tensor0SSpace.toModel
      ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (slotExtend (I := I) (M := M) g₀ 1 3
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          perm210).toSection x) D) u =
      Tensor0SSpace.toModel D
        ![rs13ContrVec (I := I) (M := M) x
          (show Tensor0SBundle.TensorRSSpace 1 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) ![u 1, u 2, u 3], u 0] := by
    set D' : Tensor0SSpace 2 I x := Tensor0SSpace.ofModel (I := I) (x := x)
      (ContinuousMultilinearMap.domDomCongr perm210
        (Tensor0SSpace.toModel D)) with hD'_def
    have h1 : ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 4 I x from
        (reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 4
          (slotExtend (I := I) (M := M) g₀ 1 3
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)))
          perm210).toSection x) D) =
        slotExtendPointwise (I := I) (M := M) 1 3 x
          (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D' := by
      rw [hD'_def]
      exact reindexCoefficientInputSlotsFiber_apply (I := I) 2 4 perm210 x _ D
    rw [h1]
    conv_lhs => rw [show u = Fin.cons (u 0) (Matrix.vecTail u) from (Fin.cons_self_tail u).symm]
    rw [slotExtendFib_apply_eval (I := I) (M := M) 1 3 x
      (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
        (covGrad (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D' (u 0) (Matrix.vecTail u)]
    rw [rs13ContrVec_pairing (I := I) (M := M) x
      (show Tensor0SBundle.TensorRSSpace 1 3 I x from
        (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
      ((tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) D'
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (u 0)))
      (Matrix.vecTail u)]
    rw [TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M) (n := 1) D'
      (u 0)
      (fun _ : Fin 1 => rs13ContrVec (I := I) (M := M) x
        (show Tensor0SBundle.TensorRSSpace 1 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) (Matrix.vecTail u))]
    rw [hD'_def, Tensor0SSpace.toModel_ofModel, ContinuousMultilinearMap.domDomCongr_apply]
    rw [hvec]
    congr 1
    funext j
    fin_cases j <;> rfl
  exact hL.trans hR.symm

/-- The six contractions in the quadratic part of the Ricci linearization.
For a symmetric input, interchanging the two input slots acts by the identity.
The same expression therefore describes both the kernel and its action on a
symmetric tensor, with a different choice of the map `swap`. -/
def ricciQuadraticKernelSum {α : Type*} [Add α]
    (nested : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 4) → α)
    (direct : Equiv.Perm (Fin 4) → α) (swap : α → α) : α :=
  nested perm3102 perm43201 + swap (nested perm3102 perm42301) +
    nested perm3120 perm43102 + swap (direct perm41302) +
    direct perm41203 + swap (nested perm3120 perm42103)

/-- A common squared-norm estimate for the quadratic kernel, both pointwise and
in Sobolev spaces. Slot swaps are isometries in either setting. -/
theorem ricciQuadraticKernelSum_le {α : Type*} [AddCommMonoid α] (f : α → ℝ)
    (nested : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 4) → α)
    (direct : Equiv.Perm (Fin 4) → α) (swap : α → α) (Q : ℝ)
    (hsum : ∀ F : Fin 6 → α, f (∑ i, F i) ≤
      ((Finset.univ : Finset (Fin 6)).card : ℝ) * ∑ i, f (F i))
    (hswap : ∀ A, f (swap A) = f A)
    (hnested : ∀ ρ σ, f (nested ρ σ) ≤ Q) (hdirect : ∀ σ, f (direct σ) ≤ Q) :
    f (ricciQuadraticKernelSum nested direct swap) ≤ 36 * Q := by
  have h := hsum ![nested perm3102 perm43201, swap (nested perm3102 perm42301),
    nested perm3120 perm43102, swap (direct perm41302),
    direct perm41203, swap (nested perm3120 perm42103)]
  simp [Fin.sum_univ_succ, hswap] at h
  simp only [ricciQuadraticKernelSum, add_assoc]
  refine h.trans ?_
  linarith only [hnested perm3102 perm43201, hnested perm3102 perm42301,
    hnested perm3120 perm43102, hdirect perm41302, hdirect perm41203,
    hnested perm3120 perm42103]

/-- Taking differences commutes with the six contractions on symmetric inputs. -/
theorem ricciQuadraticKernelSum_sub {α : Type*} [AddCommGroup α]
    (n n' : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 4) → α)
    (d d' : Equiv.Perm (Fin 4) → α) :
    ricciQuadraticKernelSum n d id - ricciQuadraticKernelSum n' d' id =
      ricciQuadraticKernelSum (fun i j => n i j - n' i j) (fun j => d j - d' j) id := by
  simp only [ricciQuadraticKernelSum, id_eq, add_sub_add_comm]

def ricciQuadraticConnectionInner
    (g gm : SmoothRiemannianMetric I M) (ρ : Equiv.Perm (Fin 3)) :
    SmoothCcTensor g 2 3 :=
  ccOperatorFieldComp g 2 3 3
    (permCoeff g ρ)
    (connectionDifferenceContrInsertionInnerField g gm)

/-- Insert the outer connection difference and permute the four outputs. -/
def ricciQuadraticConnectionBlock
    (g gm : SmoothRiemannianMetric I M) {r : ℕ} (pm : Equiv.Perm (Fin 4))
    (Z : SmoothCcTensor g r 3) : SmoothCcTensor g r 4 :=
  ccOperatorFieldComp g r 4 4
    (permCoeff g pm)
    (ccOperatorFieldComp g r 3 4
      (connectionDifferenceContravariantInsertionField g gm) Z)

def ricciConnectionDifferenceQuadraticKernel (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  ricciQuadraticKernelSum
    (fun mid out => ricciQuadraticConnectionBlock g gm out
      (ricciQuadraticConnectionInner g gm mid))
    (fun out => ricciQuadraticConnectionBlock g gm out
      (connectionDifferenceContrInsertionInnerField g gm))
    (fun A => reindexCoefficientInputSlots g 2 4 A perm210)

def ricciCovariantDerivativeConnectionDifferenceKernel (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  -(ccOperatorFieldComp g 2 4 4 (permCoeff g perm43012)
    (connectionDifferenceGradContrInsertionField g gm)) -
  reindexCoefficientInputSlots g 2 4 (ccOperatorFieldComp g 2 4 4 (permCoeff g perm42013)
    (connectionDifferenceGradContrInsertionField g gm)) perm210

def linearizedRicciConnectionDifferenceOrder0KernelField (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 4 :=
  ricciConnectionDifferenceQuadraticKernel g gm + ricciCovariantDerivativeConnectionDifferenceKernel g gm

omit [SigmaCompactSpace M] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0KernelField_toSection
    (g gm : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder0KernelField g gm).toSection x =
      linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
        ((connectionDifferenceSection gm g).toSection x)
        ((covGrad g 1 2 (connectionDifferenceSection gm g)).toSection x) := by
  rw [linearizedRicciConnectionDifferenceOrder0KernelField,
    ricciCovariantDerivativeConnectionDifferenceKernel, ← add_sub_assoc, ← sub_eq_add_neg]
  simp only [ricciConnectionDifferenceQuadraticKernel, ricciQuadraticKernelSum,
    ricciQuadraticConnectionBlock, ricciQuadraticConnectionInner, SmoothCcTensor.toSection_add,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_add, ContMDiffSection.coe_sub,
    Pi.add_apply, Pi.sub_apply, operatorFieldComposition_toSection,
    reindexCoefficientInputSlots_toSection, connectionDifferenceContravariantInsertionField_toSection,
    connectionDifferenceContrInsertionInnerField_toSection, connectionDifferenceGradContrInsertionField_toSection,
    permCoeff_toSection, reindexCoefficientInputSlotsFiber_eq_comp_slotPermCLM]
  unfold linearizedRicciConnectionDifferenceOrder0CLM
  simp only [ContinuousLinearMap.comp_assoc]

omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder0CoeffField g₀ g₁ =
      ccOperatorFieldComp g₀ 2 4 2
        (ricciCometricFourTraceCastG0 g₀ g₁)
        (linearizedRicciConnectionDifferenceOrder0KernelField g₀ g₁) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [linearizedRicciConnectionDifferenceOrder0CoeffField_toSection,
    operatorFieldComposition_toSection, ricciCometricFourTraceCastG0_toSection,
    linearizedRicciConnectionDifferenceOrder0KernelField_toSection]
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]

def ricciConnectionDifferenceQuadraticTerm (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 2 :=
  ccOperatorFieldComp g 2 4 2
    (ricciCometricFourTraceCastG0 g gm)
    (ricciConnectionDifferenceQuadraticKernel g gm)

def ricciCovariantDerivativeConnectionDifferenceTerm (g gm : SmoothRiemannianMetric I M) :
    SmoothCcTensor g 2 2 :=
  ccOperatorFieldComp g 2 4 2
    (ricciCometricFourTraceCastG0 g gm)
    (ricciCovariantDerivativeConnectionDifferenceKernel g gm)

omit [SigmaCompactSpace M] in
theorem ricciCoeff_split (g gm : SmoothRiemannianMetric I M) :
    linearizedRicciConnectionDifferenceOrder0CoeffField g gm =
      ricciConnectionDifferenceQuadraticTerm g gm +
        ricciCovariantDerivativeConnectionDifferenceTerm g gm := by
  rw [linearizedRicciConnectionDifferenceOrder0CoeffField_eq_ricciCometricFourTrace_comp_kernelField,
    linearizedRicciConnectionDifferenceOrder0KernelField, operatorFieldComposition_add_right]
  rfl

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContrInsertionInnerField_le
    (g gm : SmoothRiemannianMetric I M) (m : ℕ) (x : M) :
    riemannianFiberNormSq g 2 (3 + m) x
        ((iteratedCovGrad g 2 3 m (connectionDifferenceContrInsertionInnerField g gm)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) * riemannianFiberNormSq g 1 (2 + m) x
        ((iteratedCovGrad g 1 2 m (connectionDifferenceSection gm g)).toSection x) := by
  rw [connectionDifferenceContrInsertionInnerField_eq_reindex_slotExtend,
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq]
  exact riemannianFiberNormSq_iteratedCovGrad_slotExtend_le g 1 2 (connectionDifferenceSection gm g) m x

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceGradContrInsertionField_le
    (g gm : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 2 (4 + i) x
        ((iteratedCovGrad g 2 4 i (connectionDifferenceGradContrInsertionField g gm)).toSection x) ≤
      (Module.finrank ℝ E : ℝ) * riemannianFiberNormSq g 1 (2 + (i + 1)) x
        ((iteratedCovGrad g 1 2 (i + 1) (connectionDifferenceSection gm g)).toSection x) := by
  rw [connectionDifferenceGradContrInsertionField_eq_reindex_slotExtend,
    riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq]
  refine (riemannianFiberNormSq_iteratedCovGrad_slotExtend_le g 1 3
    (covGrad g 1 2 (connectionDifferenceSection gm g)) i x).trans ?_
  rw [riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs]

omit [SigmaCompactSpace M] in
/-- To control the six contractions it suffices to estimate one composition
for any inner field with the same pointwise derivative norms at every point.
The outer permutations and input swaps are isometries. -/
theorem riemannianFiberNormSq_iteratedCovGrad_ricciConnectionDifferenceQuadraticKernel_le
    (g gm : SmoothRiemannianMetric I M) (i : ℕ) (x : M) {Q : ℝ}
    (h : ∀ W : SmoothCcTensor g 2 3,
      (∀ m y, riemannianFiberNormSq g 2 (3 + m) y ((iteratedCovGrad g 2 3 m W).toSection y) =
        riemannianFiberNormSq g 2 (3 + m) y ((iteratedCovGrad g 2 3 m
          (connectionDifferenceContrInsertionInnerField g gm)).toSection y)) →
      riemannianFiberNormSq g 2 (4 + i) x ((iteratedCovGrad g 2 4 i
        (ccOperatorFieldComp g 2 3 4 (connectionDifferenceContravariantInsertionField g gm) W)).toSection x) ≤ Q) :
    riemannianFiberNormSq g 2 (4 + i) x
      ((iteratedCovGrad g 2 4 i (ricciConnectionDifferenceQuadraticKernel g gm)).toSection x) ≤ 36 * Q := by
  unfold ricciConnectionDifferenceQuadraticKernel
  refine ricciQuadraticKernelSum_le
    (fun A : SmoothCcTensor g 2 4 => riemannianFiberNormSq g 2 (4 + i) x
      ((iteratedCovGrad g 2 4 i A).toSection x))
    _ _ _ Q (fun F => by
      rw [iteratedCovGrad_sum, SmoothCcTensor.toSection_sum_apply]
      exact riemannianFiberNormSq_sum_le_card_mul g 2 (4 + i) x Finset.univ
        (fun j => (iteratedCovGrad g 2 4 i (F j)).toSection x))
    (fun A => riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq g 2 4 A perm210 i x) ?_ ?_
  · intro mid out
    rw [ricciQuadraticConnectionBlock, operatorFieldComposition_permCoeff_left,
        riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection]
    apply h
    intro m _
    rw [ricciQuadraticConnectionInner, operatorFieldComposition_permCoeff_left,
        riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection]
  · intro out
    rw [ricciQuadraticConnectionBlock, operatorFieldComposition_permCoeff_left,
        riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection]
    exact h _ fun _ _ => rfl

omit [SigmaCompactSpace M] in
/-- A pointwise triangle inequality retaining the highest derivative of the
connection difference separately from the six quadratic contractions. -/
theorem sqrt_riemannianFiberNormSq_iteratedCovGrad_orderZeroKernel_le
    (g gm : SmoothRiemannianMetric I M) (i : ℕ) (x : M) {Q : ℝ}
    (hquad : riemannianFiberNormSq g 2 (4 + i) x
      ((iteratedCovGrad g 2 4 i (ricciConnectionDifferenceQuadraticKernel g gm)).toSection x) ≤ 36 * Q) :
    Real.sqrt (riemannianFiberNormSq g 2 (4 + i) x ((iteratedCovGrad g 2 4 i
      (linearizedRicciConnectionDifferenceOrder0KernelField g gm)).toSection x)) ≤
      6 * Real.sqrt Q + 2 * Real.sqrt (riemannianFiberNormSq g 2 (4 + i) x
        ((iteratedCovGrad g 2 4 i (connectionDifferenceGradContrInsertionField g gm)).toSection x)) := by
  simp only [linearizedRicciConnectionDifferenceOrder0KernelField,
    ricciCovariantDerivativeConnectionDifferenceKernel, operatorFieldComposition_permCoeff_left,
    iteratedCovGrad_add, iteratedCovGrad_sub, iteratedCovGrad_neg,
    SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_neg,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, ContMDiffSection.coe_neg,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  refine (sqrt_riemannianFiberNormSq_add_le g 2 (4 + i) x _ _).trans (add_le_add ?_ ?_)
  · refine (Real.sqrt_le_sqrt hquad).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36), show Real.sqrt 36 = 6 by norm_num]
  · refine (sqrt_riemannianFiberNormSq_sub_le g 2 (4 + i) x _ _).trans_eq ?_
    rw [riemannianFiberNormSq_neg,
      riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq,
      riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection,
      riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongrSection, two_mul]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
