/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fully faithful functors of sites

This file owns the unit and counit isomorphisms on sheaf categories induced by
a fully faithful functor that is both continuous and cocontinuous.  The
bundled statements accept local full-faithfulness evidence directly; companion
instances serve ordinary typeclass-driven applications.
-/

@[expose] public section

open CategoryTheory

universe w vC vD uC uD

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (u : C ⥤ D)
variable {A : Type w} [Category A]

namespace FullyFaithful

end FullyFaithful

end CategoryTheory.Functor
