/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Kernel

/-!
# Functorial sections with support in a closed subset

This module specializes the coefficient-generic ambient kernel functor to additive sheaves and
then restricts it to the closed subspace.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe w u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport

section Generic

variable {X : TopCat.{w}} {Z : Set X}
variable {C : Type u} [Category.{w} C]
variable {FC : C → C → Type w} {CC : C → Type w}
variable [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{w} C FC]
variable [IsAlgebraicStructure C (CategoryTheory.forget C)]
variable [HasColimits C] [HasZeroMorphisms C]

/-- Remark 17.6.2 (01AY): the coefficient-generic sheaf on the closed subspace obtained by
restricting the ambient kernel of restriction to the open complement. -/
@[stacks 01AY "closed-subspace sheaf"]
def sheaf (hZ : IsClosed Z) (F : X.Sheaf C) :
    (TopCat.of Z).Sheaf C :=
  (Sheaf.pullback C (TopCat.subsetInclusion Z)).obj (object hZ F)

/-- The morphism between ambient closed-support objects induced by a morphism of sheaves. -/
abbrev subsheafMap
    (hZ : IsClosed Z) {F G : X.Sheaf C} (f : F ⟶ G) :
    object hZ F ⟶ object hZ G :=
  (ambientFunctor (C := C) hZ).map f

/-- Remark 17.6.2 (01AY) (3): the coefficient-generic functor sending a sheaf on `X` to its sheaf
of sections vanishing on the complement of the closed subset `Z`. -/
@[stacks 01AY "(3)"]
noncomputable def functor (hZ : IsClosed Z) :
    CategoryTheory.Functor (X.Sheaf C) ((TopCat.of Z).Sheaf C) :=
  ambientFunctor (C := C) hZ ⋙ Sheaf.pullback C (TopCat.subsetInclusion Z)

end Generic

section AddCommGrp

variable {X : TopCat.{u}} {Z : Set X}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

end AddCommGrp

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport

end
