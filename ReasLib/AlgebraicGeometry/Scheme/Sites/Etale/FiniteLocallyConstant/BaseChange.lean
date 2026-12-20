/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteLocallyConstant.LocalAlgebra
public import Mathlib.RingTheory.Flat.Equalizer

/-!
# Base change of the affine finite locally constant algebra

A fixed trivializing affine cover is pulled back along an affine étale map. Native flat
base change of the literal equalizer provides the inverse on algebras, while actual tensor
coordinates and sheaf gluing compare it with the intrinsic function ring on the new base.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.FiniteLocallyConstant

variable {X : Scheme.{u}}
variable [HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]
variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (Type (u + 1))]
variable (F : Sheaf X.smallEtaleTopology (Type (u + 1))) [Sheaf.IsFiniteLocallyConstant F]
variable {U V : X.Etale} [IsAffine U.left] [IsAffine V.left] (f : V ⟶ U)

/-- Base scalars restrict along the actual affine étale arrow. -/
abbrev baseChangeBaseAlgebra : Algebra Γ(U.left, ⊤) Γ(V.left, ⊤) :=
  f.left.appTop.hom.toAlgebra

/-- A chart of the original finite cover, pulled back to the new affine base. -/
def baseChangeChart (i : finiteAffineIndex F U) : X.Etale :=
  pullback f (selectedChartMap F U i)

/-- The native étale-site pullback is a pullback of the underlying schemes. -/
theorem baseChangeChart_isPullback (i : finiteAffineIndex F U) :
    IsPullback (pullback.fst f (selectedChartMap F U i)).left
      (pullback.snd f (selectedChartMap F U i)).left f.left (selectedChartMap F U i).left :=
  IsPullback.map (Over.forget X)
    (IsPullback.map (Scheme.Etale.forget X)
      (IsPullback.of_hasPullback f (selectedChartMap F U i)))

instance baseChangeChart_isAffine (i : finiteAffineIndex F U) :
    IsAffine (baseChangeChart F f i).left :=
  IsAffine.of_isPullback (baseChangeChart_isPullback F f i)

/-- The trivialization on a pulled chart is the actual original trivialization restricted to it. -/
def baseChangeChartIso (i : finiteAffineIndex F U) :
    F.over (baseChangeChart F f i) ≅
      (constantSheaf (X.smallEtaleTopology.over (baseChangeChart F f i)) (Type (u + 1))).obj
        (selectedLabels F U i) :=
  restrictChartIso F (pullback.snd f (selectedChartMap F U i))
    (selectedLabels F U i) (finiteAffineChartIso F U i)

/-- Pullback of the actual covering sieve gives a covering family on the new slice. -/
theorem baseChangeCharts_coversTop :
    (X.smallEtaleTopology.over V).CoversTop
      (fun i : finiteAffineIndex F U ↦ Over.mk (pullback.fst f (selectedChartMap F U i))) := by
  let c (i : finiteAffineIndex F U) := Over.mk (pullback.fst f (selectedChartMap F U i))
  let g (i : finiteAffineIndex F U) : c i ⟶ Over.mk (𝟙 V) :=
    Over.homMk (pullback.fst f (selectedChartMap F U i)) (Category.comp_id _)
  apply (GrothendieckTopology.coversTop_iff_of_isTerminal
    (X.smallEtaleTopology.over V) (Over.mk (𝟙 V)) Over.mkIdTerminal c).mpr
  rw [← Sieve.ofArrows_eq_ofObjects Over.mkIdTerminal c g]
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  change Sieve.ofArrows (fun i : finiteAffineIndex F U ↦ pullback f (selectedChartMap F U i))
    (fun i ↦ pullback.fst f (selectedChartMap F U i)) ∈ X.smallEtaleTopology V
  rw [Sieve.ofArrows_eq_pullback_of_isPullback (selectedChartMap F U)
    (fun i ↦ IsPullback.of_hasPullback f (selectedChartMap F U i))]
  apply X.smallEtaleTopology.pullback_stable f
  apply (Scheme.ofArrows_mem_smallEtaleTopology_iff (selectedChartMap F U)).mpr
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, y, hy⟩ := (finiteAffineCover F U).cover x
  exact Set.mem_iUnion.mpr ⟨i, y, hy⟩

/-- Native affine section pushouts identify each pulled chart ring with the scalar tensor product. -/
def baseChangeChartTensorEquiv (i : finiteAffineIndex F U) :
    letI := baseChangeBaseAlgebra f
    letI := chartBaseAlgebra F U i
    Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] Γ((selectedChart F U i).left, ⊤) ≃+*
      Γ((baseChangeChart F f i).left, ⊤) := by
  letI := baseChangeBaseAlgebra f
  letI := chartBaseAlgebra F U i
  exact ((CommRingCat.isPushout_tensorProduct Γ(U.left, ⊤)
      Γ(V.left, ⊤) Γ((selectedChart F U i).left, ⊤)).isoIsPushout
      (CommRingCat.of Γ(V.left, ⊤))
      (CommRingCat.of Γ((selectedChart F U i).left, ⊤))
      (isPushout_appTop_of_isPullback (baseChangeChart_isPullback F f i))).commRingCatIsoToRingEquiv

/-- The scalar-extended covering algebra has the actual finite product of pulled-chart coordinates. -/
def baseChangedCoverTensorEquiv :
    letI := baseChangeBaseAlgebra f
    letI := coveringAlgebraBaseAlgebra F U
    Γ(V.left, ⊤) ⊗[Γ(U.left, ⊤)] coveringAlgebra F U ≃+*
      ∀ i : finiteAffineIndex F U, chartAlgebra (baseChangeChart F f i) (selectedLabels F U i) := by
  letI := baseChangeBaseAlgebra f
  letI : ∀ i : finiteAffineIndex F U,
      Algebra Γ(U.left, ⊤) Γ((selectedChart F U i).left, ⊤) := fun i ↦ chartBaseAlgebra F U i
  exact (Algebra.TensorProduct.piRight Γ(U.left, ⊤) Γ(U.left, ⊤) Γ(V.left, ⊤)
    (fun i : finiteAffineIndex F U ↦ chartAlgebra (selectedChart F U i) (selectedLabels F U i))).toRingEquiv.trans
      ((RingEquiv.piCongrRight fun i ↦
        (Algebra.TensorProduct.piRight Γ(U.left, ⊤) Γ(U.left, ⊤) Γ(V.left, ⊤)
          (fun _ : Fin (Nat.card (selectedLabels F U i)) ↦ Γ((selectedChart F U i).left, ⊤))).toRingEquiv.trans
            (RingEquiv.piCongrRight fun _ ↦ baseChangeChartTensorEquiv F f i)))

/-- The étale base map supplies a complete native flatness certificate. -/
theorem baseChangeBase_flat :
    letI := baseChangeBaseAlgebra f
    Module.Flat Γ(U.left, ⊤) Γ(V.left, ⊤) := by
  letI := baseChangeBaseAlgebra f
  exact RingHom.flat_algebraMap_iff.mp f.left.flat_appTop

end AlgebraicGeometry.Scheme.FiniteLocallyConstant
