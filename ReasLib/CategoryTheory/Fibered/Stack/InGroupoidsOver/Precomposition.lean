/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Precomposition for stacks in groupoids

This module packages precomposition from the Hom category of stacks in groupoids to the
ambient Hom category of groupoid-fibered categories.  The source of the comparison morphism
need not itself be a stack.

## Main declarations

* `CategoryTheory.StackOver.Groupoids.Hom.precomp` -- precomposition in the
  groupoid-fibered bicategory.
* `CategoryTheory.FiberedCategoryOver.Groupoids.Hom.IsLocalEquivalence.lift` -- the
  source-facing factorization through a local-equivalence presentation.
* `CategoryTheory.FiberedCategoryOver.Groupoids.Hom.IsStackification.lift` -- the same
  factorization directly from the stackification predicate.
* `CategoryTheory.FiberedCategoryOver.Groupoids.Hom.IsStackification.liftIsoUnique` -- the
  uniquely compatible comparison between two chosen factorizations.
* `CategoryTheory.StackOver.Groupoids.Hom.precomp_isEquivalence` -- the universal-property
  consequence for a local equivalence into a stack in groupoids.
* `CategoryTheory.FiberedCategoryOver.Groupoids.Hom.IsStackification.precomp_isEquivalence` --
  the same consequence from the descent-theoretic stackification predicate.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory

namespace StackOver.Groupoids.Hom

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end StackOver.Groupoids.Hom

namespace FiberedCategoryOver.Groupoids.Hom.IsLocalEquivalence

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end FiberedCategoryOver.Groupoids.Hom.IsLocalEquivalence

namespace FiberedCategoryOver.Groupoids.Hom.IsStackification

variable {C : Type u} [Category.{v} C]
variable {J : GrothendieckTopology C}

end FiberedCategoryOver.Groupoids.Hom.IsStackification

end CategoryTheory
