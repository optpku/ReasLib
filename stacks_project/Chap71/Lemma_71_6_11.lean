/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Pullback

/-!
# Lemma 71.6.11

The pullback of an effective Cartier divisor on an algebraic space is defined
when weakly associated points of the source map outside the divisor, or when
the morphism is flat.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 71.6.11 (1): if every weakly associated point of `X'` maps outside
`D.pointsSet`, then the pullback of the effective Cartier divisor `D` along `f`
is defined. -/

/- Lemma 71.6.11 (2): the pullback of an effective Cartier divisor along a flat
morphism of algebraic spaces is defined. -/

