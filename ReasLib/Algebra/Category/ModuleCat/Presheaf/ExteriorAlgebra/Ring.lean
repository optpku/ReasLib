/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ring-valued exterior-algebra presheaves

This file retains the multiplicative structure of the sectionwise exterior algebra and relates
its underlying additive presheaf to the existing module-presheaf construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.ExteriorAlgebra

variable {C : Type u} [Category.{v} C]
variable (R : Cᵒᵖ ⥤ CommRingCat.{w})
variable (F : PresheafOfModules.{w} (ringPresheaf R))

/-- The exterior algebra of a module of sections, retaining its ring structure. -/
abbrev ringObj (U : Cᵒᵖ) : RingCat.{w} :=
  RingCat.of (ExteriorAlgebra (R.obj U) (sectionObj R F U))

/-- The multiplicative restriction map between sectionwise exterior algebras. -/
noncomputable abbrev ringMap {U V : Cᵒᵖ} (i : U ⟶ V) :
    ringObj R F U ⟶ ringObj R F V :=
  RingCat.ofHom (ModuleCat.exteriorAlgebra.mapRestrictScalarsRingHom
    (R.map i).hom (sectionRestriction R F i))

/-- The objectwise structural ring map into the sectionwise exterior algebra. -/
noncomputable abbrev ringUnitApp (U : Cᵒᵖ) :
    (ringPresheaf R).obj U ⟶ ringObj R F U :=
  RingCat.ofHom
    (algebraMap (R.obj U) (ExteriorAlgebra (R.obj U) (sectionObj R F U)))

end PresheafOfModules.ExteriorAlgebra
