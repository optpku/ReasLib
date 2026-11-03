/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.EllipticCurve.Family
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Yoneda

/-!
# The fibre-product functor of elliptic curves

This file owns the functor `Schemeᵒᵖ ⥤ Type` sending a test scheme `T` to triples
`(a, a', α)` consisting of morphisms `a : T ⟶ S`, `a' : T ⟶ S'` and an isomorphism
of elliptic curves over `T` from `a* E` to `a'* E'`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.EllipticCurve

variable {S S' : Scheme.{u}} (E : Over S) (zero : S ⟶ E.left)
  (E' : Over S') (zero' : S' ⟶ E'.left)

namespace Triple

variable {E zero E' zero'}

end Triple

end AlgebraicGeometry.EllipticCurve
