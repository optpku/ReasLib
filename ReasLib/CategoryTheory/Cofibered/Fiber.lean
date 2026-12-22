/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Cofibered.Pushforward

/-!
# Covariant action on fibres

Opposite-fibre conversion transports the reindexing action of a cleavage of `p.op` to
pushforward functors between the standard fibres of `p`.
-/

@[expose] public section

universe u v uF vF

namespace CategoryTheory

open Opposite
open _root_.CategoryTheory.Functor Fiber

variable {C : Type u} [Category.{v} C]
variable {F : Type uF} [Category.{vF} F]

/-- The object of `p.op.Fiber (op U)` corresponding to an object of `p.Fiber U`. -/
def Functor.toOpFiber (p : F ⥤ C) {U : C} (x : p.Fiber U) : p.op.Fiber (op U) :=
  ⟨op x.1, congrArg op x.property⟩

/-- The object of `p.Fiber U` corresponding to an object of `p.op.Fiber (op U)`. -/
def Functor.fromOpFiber (p : F ⥤ C) {U : C} (x : p.op.Fiber (op U)) : p.Fiber U :=
  ⟨unop x.1, congrArg unop x.property⟩

end CategoryTheory
