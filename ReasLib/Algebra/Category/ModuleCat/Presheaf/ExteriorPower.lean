/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.RestrictScalars
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing

/-!
# Exterior powers of module presheaves

For a presheaf of commutative rings `𝒪`, this file constructs the sectionwise exterior-power
presheaf of a presheaf of modules over the underlying ring presheaf.  Restriction maps are built
from `ModuleCat.exteriorPower.mapRestrictScalars`, so no ambient scalar action has to be replaced.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace PresheafOfModules.ExteriorPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : CategoryTheory.Functor Cᵒᵖ CommRingCat.{w})

/-- The degree-`n` exterior power of the module of sections over one object of the site. -/
abbrev obj (F : PresheafOfModules.{max w z} (ringPresheaf 𝒪)) (n : ℕ) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  (sectionObj 𝒪 F U).exteriorPower n

/-- The restriction morphism on sectionwise degree-`n` exterior powers. -/
noncomputable def map (F : PresheafOfModules.{max w z} (ringPresheaf 𝒪)) (n : ℕ)
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    obj 𝒪 F n U ⟶
      (ModuleCat.restrictScalars (𝒪.map i).hom).obj (obj 𝒪 F n V) :=
  ModuleCat.exteriorPower.mapRestrictScalars (𝒪.map i).hom (sectionRestriction 𝒪 F i) n

end PresheafOfModules.ExteriorPower
