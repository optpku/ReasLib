/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.L2.SmoothSections.ParametricSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.ApplicationJets
import ReasLib.Geometry.DifferentialGeometry.Bundle.ContinuousLinearMapSection.ParametricSmoothness
import ReasLib.Geometry.DifferentialGeometry.Bundle.Hom
import ReasLib.Geometry.DifferentialGeometry.Tensor.Multilinear.BundleCurry

/-!
# Composition and slot extension of smooth tensor families

Slot extension amounts to currying the input, composing with the tensor
operator and uncurrying the result. All three operations are smooth over
the projection onto the manifold.
-/

noncomputable section

open Bundle Set Manifold DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff

namespace DifferentialGeometry.Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

namespace JointlySmoothCcTensorFamily

variable (g : SmoothRiemannianMetric I M) {S : Set ℝ}

theorem comp [CompactSpace M] [T2Space M] {a b c : ℕ}
    {A : ℝ → SmoothCcTensor g b c} {B : ℝ → SmoothCcTensor g a b}
    (hA : JointlySmoothCcTensorFamily g b c S A)
    (hB : JointlySmoothCcTensorFamily g a b S B) :
    JointlySmoothCcTensorFamily g a c S
      (fun t => ccOperatorFieldComp g a b c (A t) (B t)) :=
  ContMDiffOn.clm_bundle_comp (b := Prod.fst) hA hB

end JointlySmoothCcTensorFamily

variable [CompactSpace M] [T2Space M]

theorem JointlySmoothCcTensorFamily.extendSlot
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set ℝ}
    (A : ℝ → SmoothCcTensor g r s)
    (hA : JointlySmoothCcTensorFamily (I := I) g r s S A) :
    JointlySmoothCcTensorFamily (I := I) g (r + 1) (s + 1) S
      (fun t => slotExtend (I := I) (M := M) g r s (A t)) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel (r + 1) ℝ E)
    (V₁ := fun x : M => Tensor0SSpace (r + 1) I x)
    (F₂ := Tensor0SModel (s + 1) ℝ E)
    (V₂ := fun x : M => Tensor0SSpace (s + 1) I x)
    (φ := fun p : M × ℝ =>
      (slotExtend (I := I) (M := M) g r s (A p.2)).toSection p.1)
    (S := S)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel (r + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk'
        (Tensor0SModel (r + 1) ℝ E)
        (E := fun x : M => Tensor0SSpace (r + 1) I x)
        p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ S) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hcur := ContMDiffOn.multilinear_bundle_curry_left
    (b := Prod.fst) (V := TangentSpace I) (k := r) hY
  have hcomp := ContMDiffOn.clm_bundle_comp (b := Prod.fst) hA hcur
  have hout := ContMDiffOn.multilinear_bundle_uncurry_left
    (b := Prod.fst) (V := TangentSpace I) (k := s) hcomp
  exact hout

theorem JointlySmoothCcTensorFamily.extendSlots
    (g : SmoothRiemannianMetric I M) {r s : ℕ} {S : Set ℝ}
    (w : ℕ) {A : ℝ → SmoothCcTensor g r s}
    (hA : JointlySmoothCcTensorFamily (I := I) g r s S A) :
    JointlySmoothCcTensorFamily (I := I) g (r + w) (s + w) S
      (fun t => slotExtendIter (I := I) (M := M) g r s w (A t)) := by
  induction w with
  | zero => exact hA
  | succ w ih => exact JointlySmoothCcTensorFamily.extendSlot g _ ih

end DifferentialGeometry.Integral.L2
