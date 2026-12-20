/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.CoefficientFields

/-! # Permutations as smooth coefficients

Composition on the left reindexes the output slots and composition on the
right reindexes the input slots. Both actions preserve each covariant jet norm.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Tensor.RSTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem permCoeff_smooth (_g : SmoothRiemannianMetric I M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel d d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel d d ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace d d I z) x
        (show Tensor0SBundle.TensorRSSpace d d I x from slotPermCLM (I := I) ρ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel d ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)
    (F₂ := Tensor0SBundle.Tensor0SModel d ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace d I z)
    (φ := fun x : M => slotPermCLM (I := I) ρ x)
  intro Y
  have h := slotPermCLM_field_contMDiff (I := I) ρ (fun x => Y x) Y.contMDiff
  refine h.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x t) rfl

/-- The bundle operator induced by a permutation of tensor slots. -/
def permCoeff (g : SmoothRiemannianMetric I M) {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    SmoothCcTensor g d d where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace d d I x from slotPermCLM (I := I) ρ x)
      contMDiff_toFun := permCoeff_smooth g ρ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [SigmaCompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem permCoeff_toSection (g : SmoothRiemannianMetric I M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (x : M) :
    (permCoeff g ρ).toSection x =
      (show Tensor0SSpace d I x →L[ℝ] Tensor0SSpace d I x from
        slotPermCLM (I := I) ρ x) := rfl

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_permCoeff_left
    (g : SmoothRiemannianMetric I M) {a d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (S : SmoothCcTensor g a d) :
    ccOperatorFieldComp g a d d
        (permCoeff g ρ) S =
      rsDomDomCongrSection g a d ρ S := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection, rsDomDomCongrSection_toSection]
  apply ContinuousLinearMap.ext
  intro D
  rw [ContinuousLinearMap.comp_apply]
  apply Tensor0SSpace.toModel_injective
  change Tensor0SSpace.toModel
      (slotPermCLM (I := I) ρ x
        ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace d I x from
          S.toSection x) D)) =
    Tensor0SSpace.toModel
      ((show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace d I x from
        tensorRSDomDomCongr ρ (S.toSection x)) D)
  rw [toModel_rsDomDomCongr_apply, slotPermCLM_apply,
    Tensor0SSpace.toModel_ofModel]

omit [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] in
theorem reindexCoefficientInputSlotsFiber_eq_comp_slotPermCLM
    {r s : ℕ} (σ : Equiv.Perm (Fin r)) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    reindexCoefficientInputSlotsFiber (I := I) r s σ x A =
      A.comp (slotPermCLM (I := I) σ x) := by
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, ContinuousLinearMap.comp_apply, slotPermCLM_apply]

omit [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_permCoeff_right
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (A : SmoothCcTensor g r s) (e : Equiv.Perm (Fin r)) :
    ccOperatorFieldComp g r r s A (permCoeff g e) =
      reindexCoefficientInputSlots g r s A e := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [operatorFieldComposition_toSection, reindexCoefficientInputSlots_toSection,
    reindexCoefficientInputSlotsFiber_eq_comp_slotPermCLM, permCoeff_toSection]

/-- Permuting the output slots is an isometry at every derivative order. -/
theorem covariantJetNormSq_comp_permCoeff (g : SmoothRiemannianMetric I M)
    (k : ℕ) {r s : ℕ} (ρ : Equiv.Perm (Fin s)) (T : SmoothCcTensor g r s) :
    covariantJetNormSq g k (ccOperatorFieldComp g r s s (permCoeff g ρ) T) =
      covariantJetNormSq g k T := by
  rw [operatorFieldComposition_permCoeff_left,
    covariantJetNormSq_rsDomDomCongrSection]

end DifferentialGeometry.Analysis.Spectral
