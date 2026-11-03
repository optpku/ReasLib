/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Effective descent for `Type`-valued localized sheaves

This leaf owns the stack-level descent interface for the pseudofunctor that
sends an object of a site to the category of `Type`-valued sheaves on its
slice site. The API is intentionally stated at the stack and fixed-cover
levels, rather than exposing a construction-specific glueing implementation.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace CategoryTheory.GrothendieckTopology.PseudofunctorOver

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) {U : C}
variable [UnivLE.{max u v, w}]

end CategoryTheory.GrothendieckTopology.PseudofunctorOver
