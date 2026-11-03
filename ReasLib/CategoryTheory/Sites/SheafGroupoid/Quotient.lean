/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.SheafGroupoid
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Stackification

/-!
# Quotient stacks of internal sheaf groupoids

The quotient is the groupoid stackification of the co-Grothendieck category
of the section-valued groupoid presheaf.
-/

@[expose] public section

noncomputable section

universe u v a

namespace CategoryTheory.SheafGroupoid

open Limits Pseudofunctor.CoGrothendieck
open Functor.IsFibered.InGroupoids.Stackification

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {B : Sheaf J (Type a)} [HasPullbacks (Sheaf J (Type a))]

end CategoryTheory.SheafGroupoid
