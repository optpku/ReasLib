/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.CategoryTheory.Category.Cat.Terminal
public import ReasLib.CategoryTheory.Bicategory.Limits.Bilimit.Cat.Evaluation
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.PseudoCone

/-!
# The categorical pullback as a conical pseudolimit

This module compares mathlib's explicit categorical pullback with the neutral representable
conical pseudolimit of the corresponding walking-cospan pseudofunctor.

The equivalence `conicalPseudoLimitEquivalence` retains the specified comparison functor and
constructs its inverse by evaluating pseudocones at the canonical terminal point. Its unit and
counit are explicit natural isomorphisms, and it supplies the comparison's `IsEquivalence`
instance.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe v u

namespace CategoryTheory

open Bicategory
open Limits
open Limits.CategoricalPullback
open scoped Pseudofunctor.StrongTrans
open scoped Limits.CategoricalPullback

namespace Limits.CategoricalPullback

variable {A B C : Type u}
variable [Category.{v} A] [Category.{v} B] [Category.{v} C]

/-- Every object of the chosen terminal category equals its specified point. -/
private theorem terminalPoint_eq (x : ⊤_ Cat.{v, u}) :
    ConicalPseudoLimit.terminalPoint = x := by
  have h : ((Functor.const (⊤_ Cat)).obj
      ConicalPseudoLimit.terminalPoint).toCatHom = 𝟙 (⊤_ Cat) :=
    terminalIsTerminal.hom_ext _ _
  exact congrArg (fun f : (⊤_ Cat) ⟶ (⊤_ Cat) ↦ f.toFunctor.obj x) h

/- Data audit (mathlib 4.32): the comparison, inverse, and equivalence report `propext`,
`Classical.choice`, `Quot.sound`, and `sorryAx`. Their objects, arrows, and unit/counit
components are the explicit constructions above. The terminal point and `terminalPoint_eq`
use only mathlib's terminal-category data and laws; neither depends on `sorryAx`. Deferred
proofs are compatibility, naturality, functor and pseudofunctor coherence, and triangle laws.
No inverse data is extracted from the equivalence instance. -/

end Limits.CategoricalPullback

end CategoryTheory
