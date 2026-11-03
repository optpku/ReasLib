/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothGroupoid.Quotient
import StacksCheckRecall

/-!
# Smooth groupoids in functors need not have smooth quotients

A smooth groupoid in functors `(U, R, s, t, c)` on `ArtinianLocalAlgCat Λ k` need
not have `[U/R]` smooth as a category cofibered in groupoids. Smoothness of the
groupoid is instead equivalent to smoothness of the quotient morphism
`U ⟶ [U/R]`.
-/

@[expose] public section

open CategoryTheory

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

/- Remark 90.23.2 (1): if `(U, R, s, t, c)` is a smooth groupoid in functors on
`ArtinianLocalAlgCat Λ k`, then the quotient `[U/R]` need not be a smooth
category cofibered in groupoids in the sense of Definition 90.9.1. -/

/- Remark 90.23.2 (2): smoothness of `(U, R, s, t, c)` is equivalent to smoothness
of the quotient morphism `U ⟶ [U/R]`. -/

end CategoryTheory.GroupoidInFunctors
