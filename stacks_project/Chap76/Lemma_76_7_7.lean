/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials.Composition
import StacksCheckRecall

/-!
# Functoriality of differential comparisons for morphisms of algebraic spaces

A commutative ladder of algebraic spaces over a scheme `S` induces the composition law
`c_{f ∘ g} = c_g ∘ g^* c_f` on the comparison morphisms of relative differentials.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

noncomputable section

universe u

/- Lemma 76.7.7: for a commutative diagram of algebraic spaces over a scheme `S`, the
differential comparisons satisfy `c_{f ∘ g} = c_g ∘ g^* c_f` as maps
`(g ≫ f)^* (relativeDifferentials h) ⟶ relativeDifferentials h''`. -/

/- The reusable owner supplies the concrete composite `c_g ∘ g^* c_f` after identifying
`(g ≫ f)^*` with `g^* ∘ f^*`. -/

