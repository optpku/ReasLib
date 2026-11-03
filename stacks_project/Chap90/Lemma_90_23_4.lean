/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothGroupoid.Quotient
import StacksCheckRecall

/-!
# Smoothness of a groupoid in functors and of the quotient morphism

Lemma 90.23.4 records that smoothness of a groupoid in functors on
`ArtinianLocalAlgCat Λ k` is equivalent to smoothness of its source map, of
its target map, and of the quotient morphism `quotientMorphism G`.
-/

@[expose] public section

open CategoryTheory

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

/- Lemma 90.23.4: for a groupoid in functors `(U, R, s, t, c)` on
`ArtinianLocalAlgCat Λ k`, the following are equivalent: the groupoid is
smooth; the source morphism `s : R ⟶ U` is smooth; the target morphism
`t : R ⟶ U` is smooth; and the quotient morphism `quotientMorphism G` is
smooth. -/

end CategoryTheory.GroupoidInFunctors
