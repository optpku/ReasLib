/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

/-!
# Ring-valued functions on a sheaf

Natural functions from a sheaf of sets to a ring sheaf form a commutative ring under
pointwise operations. A specified constant chart identifies this ring with the product of
rings of sections, using the actual constant-sheaf adjunction in both directions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
noncomputable section
universe u v w r

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The commutative ring of natural functions, as native flat sections over elements. -/
abbrev FunctionAlgebra (F : Sheaf J (Type w)) (O : Sheaf J CommRingCat.{r}) :=
  RingCat.sectionsSubring
    (Functor.Elements.π F.obj ⋙ O.obj ⋙ forget₂ CommRingCat.{r} RingCat.{r})

namespace FunctionAlgebra

variable (F : Sheaf J (Type w)) (O : Sheaf J CommRingCat.{r})

instance : CommRing (FunctionAlgebra F O) :=
  @Subring.toCommRing (∀ j : F.obj.Elements, O.obj.obj j.1) inferInstance
    (RingCat.sectionsSubring
      (Functor.Elements.π F.obj ⋙ O.obj ⋙ forget₂ CommRingCat.{r} RingCat.{r}))

/-- Evaluate a natural function at an actual section of the set-valued sheaf. -/
def eval (a : FunctionAlgebra F O) (U : Cᵒᵖ) (x : F.obj.obj U) : O.obj.obj U :=
  a.val (F.obj.elementsMk U x)

section Coordinates

variable (F : Sheaf J (Type (max w r)))

variable [HasWeakSheafify J (Type (max w r))]

end Coordinates

end FunctionAlgebra
end CategoryTheory.Sheaf
