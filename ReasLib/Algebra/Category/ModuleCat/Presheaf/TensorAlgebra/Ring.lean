/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.TensorAlgebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ring-valued tensor-algebra presheaves

This file retains the multiplicative structure of the sectionwise tensor algebra.  Its
additive-group-valued presheaf is canonically identified with the one underlying the existing
module-presheaf construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace PresheafOfModules.TensorAlgebra

variable {C : Type u} [Category.{v} C]
variable (R : Cᵒᵖ ⥤ CommRingCat.{w})
variable (F : PresheafOfModules.{w} (RingPresheaf R))

/-- The tensor algebra of a module of sections, retaining its ring structure. -/
abbrev ringObj (U : Cᵒᵖ) : RingCat.{w} :=
  RingCat.of (TensorAlgebra (R.obj U) (sectionObj R F U))

/-- The multiplicative restriction map between sectionwise tensor algebras. -/
noncomputable abbrev ringMap {U V : Cᵒᵖ} (i : U ⟶ V) :
    ringObj R F U ⟶ ringObj R F V :=
  RingCat.ofHom (restrictionRingHom R F i)

/-- The objectwise structural ring map into the sectionwise tensor algebra. -/
noncomputable abbrev ringUnitApp (U : Cᵒᵖ) :
    (RingPresheaf R).obj U ⟶ ringObj R F U :=
  RingCat.ofHom
    (algebraMap (R.obj U) (TensorAlgebra (R.obj U) (sectionObj R F U)))

end PresheafOfModules.TensorAlgebra
