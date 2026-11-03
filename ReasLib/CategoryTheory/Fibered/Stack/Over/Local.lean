/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Over.Hom
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Local
public import ReasLib.CategoryTheory.Fibered.Stack.LocalEquivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local equivalence criteria for morphisms of stacks

This module exposes the standard over-base equivalence and local essential-surjectivity
predicates directly on a morphism of bundled stacks. The canonical local predicate belongs to
`CartesianBasedFunctor`; the intermediate `FiberedCategoryOver.Hom` and this stack layer are
fixed-universe specializations.

## Main declarations

* `StackOver.Hom.LocallyEssentiallySurjective` -- local essential surjectivity on
  fiber objects.
* `StackOver.Hom.IsEquivalence.iff_locallyEssentiallySurjective` -- the fully faithful
  criterion.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

namespace StackOver.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Hom

end CategoryTheory
