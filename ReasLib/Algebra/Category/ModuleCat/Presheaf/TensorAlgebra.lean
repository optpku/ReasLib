/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.TensorAlgebra.RestrictScalars

/-!
# Tensor algebras of module presheaves

For a presheaf of commutative rings `𝒪`, this file constructs the sectionwise tensor-algebra
presheaf of a module presheaf over the underlying ring presheaf.  Restriction maps are induced by
the bundled scalar-restriction API, and the degree-one inclusions form a natural transformation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.TensorAlgebra

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The tensor algebra of the module of sections over one object of the site. -/
abbrev obj (F : PresheafOfModules.{w} (ringPresheaf 𝒪)) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  (sectionObj 𝒪 F U).tensorAlgebra

/-- The multiplicative restriction map on sectionwise tensor algebras. -/
noncomputable abbrev restrictionRingHom
    (F : PresheafOfModules.{w} (ringPresheaf 𝒪)) {U V : Cᵒᵖ} (i : U ⟶ V) :
    TensorAlgebra (𝒪.obj U) (sectionObj 𝒪 F U) →+*
      TensorAlgebra (𝒪.obj V) (sectionObj 𝒪 F V) :=
  ModuleCat.tensorAlgebra.mapRestrictScalarsRingHom
    (𝒪.map i).hom (sectionRestriction 𝒪 F i)

end PresheafOfModules.TensorAlgebra
