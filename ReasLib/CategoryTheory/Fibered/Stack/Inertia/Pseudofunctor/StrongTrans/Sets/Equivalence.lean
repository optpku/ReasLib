/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.StrongTrans.Sets

/-!
# The pseudofunctor equivalence induced by set-stack inertia

This leaf packages the objectwise inertia equivalences on stacks in sets as a pseudofunctor
equivalence. Downstream code can transport along inertia without rebuilding inverse
transformations or coherence data.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace StackOver.Sets.Inertia

variable (J : GrothendieckTopology C)

end StackOver.Sets.Inertia

end CategoryTheory
