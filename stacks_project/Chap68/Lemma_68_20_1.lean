/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.GenericPoints
import StacksCheckRecall

/-!
# Generic points of decent algebraic spaces

On a decent algebraic space, being a generic point of an irreducible component
of `|X|` is equivalent to the same property for every or some étale pointed
chart, to vanishing of the local-ring dimension, and to being a point of
codimension `0`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.20.1: Let `S` be a scheme. Let `X` be a decent algebraic space over
`S`. Let `x ∈ |X|`. The following are equivalent: `x` is a generic point of an
irreducible component of `|X|`; for any étale morphism `(Y, y) ⟶ (X, x)` of
pointed algebraic spaces, `y` is a generic point of an irreducible component of
`|Y|`; for some étale morphism `(Y, y) ⟶ (X, x)` of pointed algebraic spaces,
`y` is a generic point of an irreducible component of `|Y|`; the dimension of
the local ring of `X` at `x` is zero; and `x` is a point of codimension `0` on
`X`.

Here `|X|` is `Points X`, an étale pointed morphism is `Etale f` with
`Points.map f y = x`, generic means membership in `genericPoints`, the
dimension of the local ring is `localRingDimAt`, and a point of codimension `0`
is membership in `codimZeroPoints`. -/

/- On a decent algebraic space, a point is generic on `|X|` if and only if the
dimension of the local ring at that point is zero. -/

/- On a decent algebraic space, a point is generic on `|X|` if and only if it is
a point of codimension `0`. -/

/- On a decent algebraic space, a point `x` is generic on `|X|` if and only if
every étale pointed chart `(Y, y) ⟶ (X, x)` has `y` generic on `|Y|`. -/

/- On a decent algebraic space, a point `x` is generic on `|X|` if and only if
some étale pointed chart `(Y, y) ⟶ (X, x)` has `y` generic on `|Y|`. -/

/- Membership in `genericPoints` is preserved and reflected by étale morphisms
into a decent algebraic space. -/

end AlgebraicGeometry.AlgebraicSpace
