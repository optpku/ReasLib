/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Pullback

/-!
# Pullback of the constant étale coefficient module

For a morphism of schemes `f : X ⟶ Y` and a coefficient ring `Λ`,
`etaleConstantModulePullbackIso` identifies the inverse image of the
constant sheaf associated to the regular `Λ`-module on `Y` with the
corresponding constant sheaf on `X`. The comparison comes from uniqueness
of left adjoints, using the constant-sheaf and inverse-image adjunctions.
The module also records its forward map and the map's invertibility.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (Λ : Type u) [Ring Λ]
variable [HasSheafify X.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [HasSheafify Y.smallEtaleTopology (ModuleCat.{u} Λ)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ ModuleCat.{u} Λ,
  (smallEtalePullback f).op.HasLeftKanExtension P]

/-- Inverse image identifies a constant module sheaf with the same constant module sheaf. -/
def etaleConstantModulePullbackIso :
    (Sheaf.smallEtaleInverseImage f (ModuleCat.{u} Λ)).obj
      ((constantSheaf Y.smallEtaleTopology (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ)) ≅
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ) := by
  letI : MorphismProperty.ContainsIdentities (@AlgebraicGeometry.Etale :
      MorphismProperty Scheme.{u}) :=
    ⟨fun Z => (inferInstance : AlgebraicGeometry.Etale (𝟙 Z))⟩
  let terminalAt (Z : Scheme.{u}) : IsTerminal (globalEtale Z) := by
    exact MorphismProperty.Over.mkIdTerminal (@AlgebraicGeometry.Etale) Z
  let terminal := terminalAt Y
  let imageTerminal : IsTerminal ((smallEtalePullback f).obj (globalEtale Y)) :=
    IsTerminal.ofIso (terminalAt X) (Etale.globalEtalePullbackIso f).symm
  let sourceAdj := (constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} Λ) terminal).comp
    ((smallEtalePullback f).sheafAdjunctionContinuous (ModuleCat.{u} Λ)
      Y.smallEtaleTopology X.smallEtaleTopology)
  let targetAdj := constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ) imageTerminal
  exact (sourceAdj.leftAdjointUniq targetAdj).app (ModuleCat.of Λ Λ)

/-- The canonical constant-module pullback morphism is the forward adjunction comparison. -/
def etaleConstantModulePullbackHom := (etaleConstantModulePullbackIso f Λ).hom

/-- The canonical pullback morphism of constant module sheaves is invertible. -/
instance isIso_etaleConstantModulePullbackHom :
    IsIso (etaleConstantModulePullbackHom f Λ) := by
  unfold etaleConstantModulePullbackHom
  infer_instance

variable [∀ U : X.Etale, HasWeakSheafify (X.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [∀ U : Y.Etale, HasWeakSheafify (Y.smallEtaleTopology.over U) (ModuleCat.{u} Λ)]
variable [HasDerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u} Λ))]
variable [HasDerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u} Λ))]

end AlgebraicGeometry.Scheme.Etale

end
