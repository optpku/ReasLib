/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.AutomorphismGroup

/-!
# Isomorphisms of automorphism groups at a point

A morphism `f : X ⟶ Y` of algebraic stacks induces an isomorphism of
automorphism groups at a point `x ∈ |X|` when the equivalent conditions of
Lemma 101.19.4 hold: the comparison `G_p ⟶ G_{p ≫ f}` is an isomorphism of
algebraic spaces for some, equivalently every, field-valued representative
of `x`. Literature also says that `f` is stabilizer preserving at `x` or
fixed-point reflecting at `x`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace automorphismGroup

namespace IsIsoAt

end IsIsoAt

end automorphismGroup

end AlgebraicGeometry.AlgebraicStack
