/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Types.Basic
public import ReasLib.CategoryTheory.Groupoid.InFunctors
public import ReasLib.CategoryTheory.Cofibered.Grothendieck

/-!
# Kernel-pair groupoids of morphisms to cofibered groupoid categories
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory Limits Functor TypeCat
open scoped BasedFunctor

noncomputable section

universe u v w

namespace CategoryTheory.GroupoidInFunctors

variable {C : Type u} [Category.{v} C]
variable {U : C ⥤ Type (max v w)}
variable {F : CofiberedCategoryOver.Groupoids.{u, v, max u (max v w), v} C}

private def elementsArrow {T T' : C} (φ : T ⟶ T') (x : U.obj T) :
    { g : T ⟶ T' // U.map g x = U.map φ x } := ⟨φ, rfl⟩

private theorem homLift_op {S : Type*} [Category S] (projection : S ⥤ C)
    {T T' : C} {first last : S} {base : T ⟶ T'} {arrow : first ⟶ last}
    (lift : projection.IsHomLift base arrow) :
    projection.op.IsHomLift base.op arrow.op := by
  cases lift
  exact .map _

private theorem homLift_unop {S : Type*} [Category S] (projection : S ⥤ C)
    {T T' : Cᵒᵖ} {first last : Sᵒᵖ} {base : T ⟶ T'} {arrow : first ⟶ last}
    (lift : projection.op.IsHomLift base arrow) :
    projection.IsHomLift base.unop arrow.unop := by
  cases lift
  exact .map _

private theorem stronglyCocartesian {S : Type*} [Category S] (projection : S ⥤ C)
    [IsFibered.InGroupoids projection.op] {first last : S} (arrow : first ⟶ last) :
    projection.IsStronglyCocartesian (projection.map arrow) arrow where
  toIsHomLift := .map _
  universal_property' := by
    intro other base composite lift
    have cartesian : projection.op.IsStronglyCartesian (projection.map arrow).op arrow.op :=
      @IsFibered.isStronglyCartesian_of_isCartesian _ _ _ _ projection.op
        (IsFibered.InGroupoids.toIsFibered (self := inferInstance)) _ _ _ _ _ arrow.op
        (IsFibered.InGroupoids.all_isCartesian arrow.op)
    obtain ⟨factor, ⟨factorLift, factorization⟩, unique⟩ :=
      @IsStronglyCartesian.universal_property' _ _ _ _ projection.op _ _ _ _ _ _ cartesian
        _ base.op composite.op (homLift_op projection lift)
    refine ⟨factor.unop, ⟨homLift_unop projection factorLift, ?_⟩, ?_⟩
    · exact congrArg Quiver.Hom.unop factorization
    · intro candidate specification
      have equality := unique candidate.op
        ⟨homLift_op projection specification.1,
          congrArg Quiver.Hom.op specification.2⟩
      exact congrArg Quiver.Hom.unop equality

private theorem stronglyCocartesian_of_lift {S : Type*} [Category S] (projection : S ⥤ C)
    [IsFibered.InGroupoids projection.op] {first last : S} {T T' : C}
    (base : T ⟶ T') (arrow : first ⟶ last) (lift : projection.IsHomLift base arrow) :
    projection.IsStronglyCocartesian base arrow := by
  cases lift
  exact stronglyCocartesian projection arrow

namespace Arrow

end Arrow

end CategoryTheory.GroupoidInFunctors
