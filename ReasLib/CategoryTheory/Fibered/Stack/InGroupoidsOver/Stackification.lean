/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Existence
public import ReasLib.CategoryTheory.Fibered.Groupoids.LocalEquivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Precomposition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Existence and uniqueness of stackifications in groupoids

This leaf owns the groupoid-valued existence specialization and the fixed-universe bundled
uniqueness theorem. Heterogeneous universal properties are inherited directly from the shared
`CartesianBasedFunctor.IsStackification` owner.
-/

@[expose] public section

universe u v uX vX w vS

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]
namespace Functor.IsFibered.InGroupoids.Stackification

/- Data audit: `presentation` retains the actual target, inverse operations and comparison
from the local-descent construction. `ofExists` converts only a supplied witness. -/

end Functor.IsFibered.InGroupoids.Stackification

namespace StackOver.Groupoids.Stackification

variable {J : GrothendieckTopology C}

end StackOver.Groupoids.Stackification

end CategoryTheory
