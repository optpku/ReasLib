/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StrictTransform.FiniteFlatQuotient

/-!
# Finite-flat quotients of étale local rings after admissible blowups

A proper morphism of qcqs algebraic spaces that is étale along a closed
subspace of a quasi-compact open, and an isomorphism onto its image there,
has, after a `V`-admissible blowup, a strict transform whose étale local
rings along the closure of that subspace admit a finite flat quotient from
the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace StrictTransform

/- Lemma 81.14.4. Let `S` be a scheme. Let `f : X ⟶ Y` be a proper morphism of
quasi-compact and quasi-separated algebraic spaces over `S`. Let `V ⊂ Y` be a
quasi-compact open and write `U = f⁻¹(V)` for `(V.inverseImage f).X`, so
`f|_U = restrictTo f V`. Let `A ⊂ U` and `B ⊂ V` be closed subspaces,
with `φ : A.X ⟶ B.X` the restriction `f|_A`, an isomorphism, and assume `f` is
étale at every point of `A`. Then there exists a `V`-admissible blowing up
`b : Y' ⟶ Y` such that the strict transform `f' : X' ⟶ Y'` satisfies: for every
geometric point `ā` of the closure of `|A|` in `|X'|` there exists an ideal `I`
of `etaleLocalRing X' ā` whose quotient map `Ideal.Quotient.mk I` realises a
quotient `𝒪_{X', ā} ⟶ 𝒪` for which the composite
`etaleLocalRing Y' (ā.map f') →+* 𝒪` is a finite flat local homomorphism
onto a nonzero quotient. -/

end StrictTransform

end AlgebraicGeometry.AlgebraicSpace
