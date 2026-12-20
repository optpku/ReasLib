/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derivation.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.ClosedImmersion

/-!
# Relative differentials and the diagonal

For a morphism of schemes, the difference of the two projection sections of its diagonal
defines the canonical comparison from relative differentials to the conormal sheaf of the
diagonal.
-/

@[expose] public section

open CategoryTheory Limits TopCat TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry RelativeDerivation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials.Diagonal

variable {X S : Scheme.{u}}

/-- The inverse-image structure-sheaf map of the diagonal of a scheme morphism. -/
noncomputable abbrev diagonalStructureMap (f : X ⟶ S) :
    (TopCat.Sheaf.pullback CommRingCat.{u} (pullback.diagonal f).base).obj
        (pullback f f).sheaf ⟶ X.sheaf :=
  RingedSpace.Hom.inverseImageStructureSheafHomComm (pullback.diagonal f).toShHom

/-- The first projection gives a section of the structure-sheaf map of the diagonal. -/
noncomputable def fstSection (f : X ⟶ S) :
    X.sheaf ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} (pullback.diagonal f).base).obj
        (pullback f f).sheaf :=
  (Adjunction.leftAdjointIdIso
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (𝟙 (X : TopCat)))
    (Iso.refl _)).inv.app X.sheaf ≫
    (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun g : X ⟶ X ↦ g.base) (pullback.diagonal_fst f))).inv.app X.sheaf ≫
    (RingedSpace.Hom.StructureSheaf.compIso
      (pullback.diagonal f).toShHom (pullback.fst f f).toShHom).inv ≫
    RingedSpace.Hom.StructureSheaf.pullbackMap
      (pullback.diagonal f).toShHom (pullback.fst f f).toShHom

/-- The second projection gives a section of the structure-sheaf map of the diagonal. -/
noncomputable def sndSection (f : X ⟶ S) :
    X.sheaf ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} (pullback.diagonal f).base).obj
        (pullback f f).sheaf :=
  (Adjunction.leftAdjointIdIso
    (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} (𝟙 (X : TopCat)))
    (Iso.refl _)).inv.app X.sheaf ≫
    (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun g : X ⟶ X ↦ g.base) (pullback.diagonal_snd f))).inv.app X.sheaf ≫
    (RingedSpace.Hom.StructureSheaf.compIso
      (pullback.diagonal f).toShHom (pullback.snd f f).toShHom).inv ≫
    RingedSpace.Hom.StructureSheaf.pullbackMap
      (pullback.diagonal f).toShHom (pullback.snd f f).toShHom

end AlgebraicGeometry.Scheme.RelativeDifferentials.Diagonal
