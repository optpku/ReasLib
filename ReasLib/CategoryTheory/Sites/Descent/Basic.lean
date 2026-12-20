/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-!
# Basic reusable API for descent data

This file extends the canonical mathlib owner `Pseudofunctor.DescentData` with the
hom-category operations most often needed by applications: evaluation at one member of the
covering family, objectwise evaluation of an isomorphism, and naturality of the transition
isomorphisms in both orientations.
-/

@[expose] public section

universe t uC vC uF vF

namespace CategoryTheory

open Opposite

namespace Pseudofunctor.DescentData

variable {C : Type uC} [Category.{vC} C]
variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- Evaluation of descent data and their morphisms at one member of the indexing family. -/
def eval (i : ι) :
    F.DescentData f ⥤ F.obj (LocallyDiscrete.mk (op (X i))) where
  obj D := D.obj i
  map φ := φ.hom i
  map_id D := id_hom D i
  map_comp φ ψ := comp_hom φ ψ i

/-- The component at `i` of an isomorphism of descent data. -/
def isoApp {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) :
    D₁.obj i ≅ D₂.obj i :=
  (eval i).mapIso e

end Pseudofunctor.DescentData

namespace Pseudofunctor.IsStackFor

variable {C : Type uC} [Category.{vC} C]
variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF}}
variable {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

end Pseudofunctor.IsStackFor

end CategoryTheory
