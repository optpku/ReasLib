/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeTheoreticImage

/-!
# Scheme-theoretic closure of an open subspace

For an open immersion `j : U ⟶ X` of algebraic spaces over a scheme,
`IsSchemeTheoreticClosure` expresses that a given factorization
`U ⟶ Z ⟶ X` realizes the scheme-theoretic image of `j`.
The equivalence `isSchemeTheoreticClosure_iff` lets one use the
scheme-theoretic image predicate to recognize such a closure.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Open

/-- A factorization of an open immersion is its scheme-theoretic closure when
it is a scheme-theoretic image factorization of that open immersion. -/
def IsSchemeTheoreticClosure {S : Scheme.{u}} {X U Z : AlgebraicSpace S}
    (j : U ⟶ X) [IsOpenImmersion j] (toClosure : U ⟶ Z) (i : Z ⟶ X) : Prop :=
  IsSchemeTheoreticImage j toClosure i

/-- A factorization of an open immersion is its scheme-theoretic closure if and
only if it is a scheme-theoretic image factorization. -/
theorem isSchemeTheoreticClosure_iff {S : Scheme.{u}} {X U Z : AlgebraicSpace S}
    (j : U ⟶ X) [IsOpenImmersion j] (toClosure : U ⟶ Z) (i : Z ⟶ X) :
    IsSchemeTheoreticClosure j toClosure i ↔ IsSchemeTheoreticImage j toClosure i :=
  Iff.rfl

end AlgebraicGeometry.AlgebraicSpace.Open
