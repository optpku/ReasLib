/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Sites.Point.Basic

/-!
# Constructing site points from fiber functors

This module isolates the cover-lifting condition on a `Type`-valued functor and
the resulting construction of a `GrothendieckTopology.Point`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe u v w

namespace CategoryTheory.GrothendieckTopology.Point.Fiber

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Every element of a `J`-covering sieve lifts along one of its arrows through the
`Type`-valued functor `u`. -/
def coversLift (J : GrothendieckTopology C) (u : C ⥤ Type w) : Prop :=
  ∀ {X : C} (R : Sieve X), R ∈ J X → ∀ x : u.obj X,
    ∃ (Y : C) (f : Y ⟶ X) (_ : R f) (y : u.obj Y), u.map f y = x

/-- The concrete terminal-object and pullback condition which ensures that the category of
elements of a `Type`-valued functor is cofiltered. -/
def CofilteredElementsCondition [HasTerminal C] [HasPullbacks C]
    (u : C ⥤ Type w) : Prop :=
  (Subsingleton (u.obj (⊤_ C)) ∧ Nonempty (u.obj (⊤_ C))) ∧
    ∀ {U V W : C} (f : U ⟶ W) (g : V ⟶ W),
      Function.Surjective (pullbackComparison u f g)

/-- A `Type`-valued fiber satisfies the concrete point conditions when its terminal
fiber is unique, its pullback comparisons are surjective, and covering sieves lift
fiber elements. -/
@[stacks 00YD]
def IsPointFiber [HasTerminal C] [HasPullbacks C]
    (J : GrothendieckTopology C) (u : C ⥤ Type w) : Prop :=
  CofilteredElementsCondition u ∧ coversLift J u

section

variable [HasFiniteLimits C]

/-- The canonical site point associated to a left exact `Type`-valued functor satisfying
cover lifting. -/
noncomputable def ofCoversLift
    (u : C ⥤ Type (max u v)) [PreservesFiniteLimits u] (h : coversLift J u) :
    GrothendieckTopology.Point.{max u v} J where
  fiber := u
  isCofiltered := Functor.isCofiltered_elements u
  initiallySmall := initiallySmall_of_essentiallySmall u.Elements
  jointly_surjective := h

end

end CategoryTheory.GrothendieckTopology.Point.Fiber
