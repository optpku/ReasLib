/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.WellNighAffine.Moduli

/-!
# Étale cartesian moduli spaces of well-nigh affine stacks

An étale morphism of well-nigh affine algebraic stacks that induces
isomorphisms on automorphism groups at points fits in a 2-cartesian square
whose vertical arrows are the affine-scheme moduli spaces of Lemma 106.13.4
and whose bottom arrow is étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.IsWellNighAffine

/- Lemma 106.13.5. Let `h : X' ⟶ X` be a morphism of well-nigh affine algebraic
stacks. If `h` is étale and induces isomorphisms on automorphism groups at
every point of `|X'|` (Remark 101.19.5), and if `f : X ⟶ M.toGroupoids` is a
uniform categorical moduli space in the category of affine schemes as in
Lemma 106.13.4, then there exist an algebraic space `M'`, a uniform
categorical moduli space `f' : X' ⟶ M'.toGroupoids` in the category of affine
schemes, an étale morphism `g : M' ⟶ M`, and a 2-cell making the displayed
square cartesian. -/

end AlgebraicGeometry.AlgebraicStack.IsWellNighAffine
