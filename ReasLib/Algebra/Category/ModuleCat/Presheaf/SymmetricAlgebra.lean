/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.SymmetricAlgebra.RestrictScalars

/-!
# Symmetric algebras of module presheaves

For a presheaf of commutative rings `𝒪`, this file constructs the sectionwise symmetric-algebra
presheaf of a presheaf of modules over the underlying ring presheaf.  Restriction maps are built
from the bundled scalar-restriction API, so no ambient module or algebra instance is replaced.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricAlgebra

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The symmetric algebra of the module of sections over one object of the site. -/
abbrev obj (F : PresheafOfModules.{w} (ringPresheaf 𝒪)) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  (sectionObj 𝒪 F U).symmetricAlgebra

/-- The multiplicative restriction map on sectionwise symmetric algebras. -/
noncomputable abbrev restrictionRingHom
    (F : PresheafOfModules.{w} (ringPresheaf 𝒪)) {U V : Cᵒᵖ} (i : U ⟶ V) :
    _root_.SymmetricAlgebra (𝒪.obj U) (sectionObj 𝒪 F U) →+*
      _root_.SymmetricAlgebra (𝒪.obj V) (sectionObj 𝒪 F V) :=
  ModuleCat.symmetricAlgebra.mapRestrictScalarsRingHom
    (𝒪.map i).hom (sectionRestriction 𝒪 F i)

end PresheafOfModules.SymmetricAlgebra
