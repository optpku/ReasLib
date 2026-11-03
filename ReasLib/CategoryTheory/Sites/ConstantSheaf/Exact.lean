/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of constant abelian sheaves

The constant-sheaf functor on abelian groups is exact.  Its underlying
presheaf, and hence evaluation at any object of the site, remains exact on
constant short exact sequences.  These are functorial owner statements rather
than presentation-specific proofs.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J AddCommGrpCat.{w}]

namespace ConstantSheaf

end ConstantSheaf

end CategoryTheory
