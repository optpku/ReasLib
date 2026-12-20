/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.ExteriorAlgebra.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing

/-!
# Exterior algebras of module presheaves

For a presheaf of commutative rings `𝒪`, this file constructs the sectionwise exterior-algebra
presheaf of a module presheaf over the underlying ring presheaf.  Restriction maps use the
bundled scalar-restriction owner, so no sectionwise scalar instance is installed by the caller.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace PresheafOfModules.ExteriorAlgebra

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The underlying ring-valued presheaf of the commutative ring presheaf `𝒪`. -/
abbrev RingPresheaf := CategoryTheory.Presheaf.ringPresheafOfComm 𝒪

/-- A section module, viewed over the corresponding commutative section ring. -/
abbrev sectionObj (F : PresheafOfModules.{max w z} (RingPresheaf 𝒪)) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  F.obj U

/-- A module-presheaf restriction map, viewed along the corresponding commutative ring map. -/
abbrev restriction (F : PresheafOfModules.{max w z} (RingPresheaf 𝒪))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    sectionObj 𝒪 F U ⟶
      (ModuleCat.restrictScalars (𝒪.map i).hom).obj (sectionObj 𝒪 F V) :=
  F.map i

/-- The exterior algebra of the module of sections over one object of the site. -/
abbrev obj (F : PresheafOfModules.{max w z} (RingPresheaf 𝒪)) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  (sectionObj 𝒪 F U).exteriorAlgebra

/-- The restriction morphism on sectionwise exterior algebras. -/
noncomputable def map (F : PresheafOfModules.{max w z} (RingPresheaf 𝒪))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    obj 𝒪 F U ⟶
      (ModuleCat.restrictScalars (𝒪.map i).hom).obj (obj 𝒪 F V) :=
  ModuleCat.exteriorAlgebra.mapRestrictScalars (𝒪.map i).hom (restriction 𝒪 F i)

/-- A component of a module-presheaf morphism, viewed over the commutative section ring. -/
abbrev homApp {F G : PresheafOfModules.{max w z} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (U : Cᵒᵖ) : sectionObj 𝒪 F U ⟶ sectionObj 𝒪 G U :=
  f.app U

end PresheafOfModules.ExteriorAlgebra
