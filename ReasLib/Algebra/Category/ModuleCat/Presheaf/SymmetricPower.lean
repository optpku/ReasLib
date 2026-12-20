/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower.RestrictScalars

/-!
# Symmetric powers of module presheaves

For a presheaf of commutative rings `𝒪`, this file constructs the sectionwise symmetric-power
presheaf of a presheaf of modules over the underlying ring presheaf.  Restriction maps use the
bundled scalar-restriction target, so the construction does not replace ambient module instances.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.SymmetricPower

variable {C : Type u} [Category.{v} C]
variable (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w})

/-- The underlying ring-valued presheaf of the commutative ring presheaf `𝒪`. -/
abbrev RingPresheaf := CategoryTheory.Presheaf.ringPresheafOfComm 𝒪

/-- A section module, viewed over the corresponding commutative section ring. -/
abbrev sectionObj (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  F.obj U

/-- A module-presheaf restriction map, viewed along the corresponding commutative ring map. -/
abbrev restriction (F : PresheafOfModules.{w} (RingPresheaf 𝒪))
    {U V : Cᵒᵖ} (i : U ⟶ V) :
    sectionObj 𝒪 F U ⟶
      (ModuleCat.restrictScalars (𝒪.map i).hom).obj (sectionObj 𝒪 F V) :=
  F.map i

/-- The degree-`n` symmetric power of the module of sections over one object of the site. -/
abbrev obj (F : PresheafOfModules.{w} (RingPresheaf 𝒪)) (n : ℕ) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  (sectionObj 𝒪 F U).symmetricPower n

/-- A component of a module-presheaf morphism, viewed over the commutative section ring. -/
abbrev homApp {F G : PresheafOfModules.{w} (RingPresheaf 𝒪)}
    (f : F ⟶ G) (U : Cᵒᵖ) : sectionObj 𝒪 F U ⟶ sectionObj 𝒪 G U :=
  f.app U

end PresheafOfModules.SymmetricPower
