/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.KeelMori.Etale

/-!
# Cartesian squares of Keel–Mori moduli spaces

An étale separated morphism of algebraic stacks that induces isomorphisms on
automorphism groups, with finite inertia on the target, fits in a 2-cartesian
square whose vertical arrows are the uniform categorical moduli spaces of
Theorem 106.13.9 and whose bottom arrow is a separated étale morphism of
algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids.Inertia
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 106.13.10. Let `h : X' ⟶ X` be a morphism of algebraic stacks.
Assume the inertia morphism `forget X : I_X ⟶ X` is finite, `h` is étale,
`h` is separated, and `h` induces isomorphisms on automorphism groups at
every point of `|X'|` (Remark 101.19.5). If `f : X ⟶ M.toGroupoids` is a
uniform categorical moduli space as in Theorem 106.13.9, then there exist an
algebraic space `M'`, a uniform categorical moduli space
`f' : X' ⟶ M'.toGroupoids`, a separated étale morphism `g : M' ⟶ M` of
algebraic spaces, and a 2-cell making the displayed square cartesian. -/

end AlgebraicGeometry.AlgebraicStack
