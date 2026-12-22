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

/-- The degree-`n` symmetric power of the module of sections over one object of the site. -/
abbrev obj (F : PresheafOfModules.{w} (ringPresheaf 𝒪)) (n : ℕ) (U : Cᵒᵖ) :
    ModuleCat (𝒪.obj U) :=
  (sectionObj 𝒪 F U).symmetricPower n

end PresheafOfModules.SymmetricPower
