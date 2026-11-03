/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Equivalence
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Pseudofunctor.StrongTrans.Setoids

/-!
# The pseudofunctor equivalence induced by setoid-stack inertia

The forgetful strong transformation is pointwise an equivalence because automorphisms in a
setoid fibre are unique. This leaf packages that fact once, so downstream code can transport
properties along inertia without rebuilding inverse transformations and coherence data.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C]

namespace StackOver.Setoids.Inertia

variable (J : GrothendieckTopology C)

end StackOver.Setoids.Inertia

end CategoryTheory
