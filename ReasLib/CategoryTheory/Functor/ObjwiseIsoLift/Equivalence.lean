/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Choice
public import ReasLib.CategoryTheory.Functor.ObjwiseIsoLift.Basic

/-!
# Equivalence from a prescribed objectwise lift

The explicit `Functor.QuasiInverse` is the root owner. The mathlib equivalence and the
proposition-level `Functor.IsEquivalence` interface are derived from it.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.objwiseIsoLift

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable (F : A ⥤ B)

namespace quasiInverse

end quasiInverse

namespace equivalence

end equivalence

/- Axiom audit: the quasi-inverse owns explicit non-Prop functor and comparison data; the
equivalence is its standard adjointification. -/

end CategoryTheory.Functor.objwiseIsoLift
