/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant diagrams and endpoint evaluation

If an indexing category has a chosen initial object, a morphism from a constant diagram is
determined by its component there.  Dually, a morphism to a constant diagram is determined at a
chosen terminal object.  This file exposes the reconstruction maps, Hom equivalences, and the two
resulting adjunctions without imposing limits or colimits on the target category.
-/

@[expose] public section

open CategoryTheory

universe uJ vJ uC vC

namespace CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
variable {C : Type uC} [Category.{vC} C]

namespace IsInitial

variable {j : J} (h : IsInitial j)

/-- Extend a morphism into the value at an initial object to a morphism from a constant diagram. -/
@[stacks 0G5Q "constant-diagram reconstruction from an initial value"]
def constTo {X : C} {F : J ⥤ C} (f : X ⟶ F.obj j) :
    (Functor.const J).obj X ⟶ F :=
  (limitOfDiagramInitial h F).homEquiv f

/-- Morphisms from a constant diagram are equivalent to morphisms into the value at an initial
object. -/
@[stacks 0G5Q "constant-diagram initial-value Hom equivalence"]
def constHomEquiv (X : C) (F : J ⥤ C) :
    ((Functor.const J).obj X ⟶ F) ≃ (X ⟶ F.obj j) :=
  (limitOfDiagramInitial h F).homEquiv.symm

end IsInitial

namespace IsTerminal

variable {j : J} (h : IsTerminal j)

/-- Extend a morphism from the value at a terminal object to a morphism into a constant diagram. -/
@[stacks 0G5Q "constant-target reconstruction from a terminal value"]
def toConst {F : J ⥤ C} {X : C} (f : F.obj j ⟶ X) :
    F ⟶ (Functor.const J).obj X :=
  (colimitOfDiagramTerminal h F).homEquiv f

/-- Morphisms from the value at a terminal object are equivalent to morphisms into a constant
diagram. -/
@[stacks 0G5Q "terminal-evaluation constant-target Hom equivalence"]
def evalHomEquiv (F : J ⥤ C) (X : C) :
    (F.obj j ⟶ X) ≃ (F ⟶ (Functor.const J).obj X) :=
  (colimitOfDiagramTerminal h F).homEquiv

end IsTerminal

end CategoryTheory.Limits
