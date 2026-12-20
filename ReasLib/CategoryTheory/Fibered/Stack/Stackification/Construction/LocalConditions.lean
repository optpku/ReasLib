/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.Groupoids
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.FiberTransport
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.LocalProperties
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Restriction
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Local models of the completed stack

Each completed object is compared on its stored cover with its stored local
objects. Hom preimages in the completion use the original prestack descent
preimage on the representative's actual cover.
-/

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v uF vF uX vX

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

/-- The arrows stored by an actual cover form a covering family. -/
theorem coverArrows_mem {U : C} (R : J.Cover U) :
    Sieve.ofArrows (fun I : R.Arrow ↦ I.Y) (fun I ↦ I.f) ∈ J U :=
  J.superset_covering
    (fun V f hf ↦ Sieve.ofArrows_mk _ _ (⟨V, f, hf⟩ : R.Arrow)) R.2

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion

namespace CategoryTheory.Functor.StackificationConstruction

variable {C : Type u} [Category.{v} C] {X : Type uX} [Category.{vX} X]
variable (J : GrothendieckTopology C) (p : X ⥤ C) (χ : p.Cleavage)

end CategoryTheory.Functor.StackificationConstruction
