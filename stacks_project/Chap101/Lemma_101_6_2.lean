/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Representable

open CategoryTheory AlgebraicGeometry Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

/- Lemma 101.6.2: Let `f : X ⟶ Y` be a morphism of algebraic stacks. The
following are equivalent: `f` is representable by algebraic spaces; the
second diagonal `Hom.diagonal (Hom.diagonal f)` is an isomorphism of stacks;
the group stack `I_{X/Y}` is trivial over `X`, i.e. the identity section
`RelativeInertia.identitySection f` is an equivalence; and for a scheme `T`
and an object `x` of `X` over `T`, the kernel of
`Isom_X(x, x) ⟶ Isom_Y(f(x), f(x))` is trivial. -/

