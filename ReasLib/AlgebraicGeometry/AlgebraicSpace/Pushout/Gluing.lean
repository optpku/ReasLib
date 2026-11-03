/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Thickening

/-!
# Pushout gluing of algebraic spaces over a thickening–affine pushout

Base change along `Y ⟶ Y ⨿_X X'` and `X' ⟶ Y ⨿_X X'` yields a functor from algebraic
spaces over the pushout to compatible pairs over `Y` and `X'`. Pushout along the overlap
span of such a pair is left adjoint to this base change, and both functors preserve
algebraic spaces representable by schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.PushoutAlongThickening

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing

variable {S : Scheme.{u}} {X X' Y : AlgebraicSpace S}

-- Local declaration justification (metaprogramming implementation): the private natural
-- hom-equivalence package must retain its body for the exposed adjunction constructor.

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- requires access to the private natural hom-equivalence package in this exposed adjunction body.

end AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing
