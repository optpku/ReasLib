/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.HomCongr
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.OppositeLocallyDiscrete

/-!
# Identity indexed functors
-/

@[expose] public section

universe uC vC uD vD uE vE uI vI uJ vJ uF vF uG vG uH vH uM vM uN vN

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

namespace Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

namespace IndexedFunctor

variable {u : C ⥤ D}
variable {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF}}
variable {G : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{vG, uG}}

/-- Naturality data for the identity indexed functor.  The ordinary functor unitors compare
restriction followed by an identity component with an identity component followed by
restriction. -/
noncomputable def idNaturality
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{vF, uF})
    {U V : C} (f : V ⟶ U) :
    (F.map f.op.toLoc).toFunctor ⋙ 𝟭 _ ≅
      𝟭 _ ⋙ (F.map ((𝟭 C).map f).op.toLoc).toFunctor :=
  Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

end IndexedFunctor

end Pseudofunctor.LocallyDiscreteOpToCat

end CategoryTheory
