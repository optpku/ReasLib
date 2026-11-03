/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Pullback
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 71.6.10
Let `S` be a scheme. Let `f : X' ⟶ X` be a morphism of algebraic spaces over `S`.
Let `D ⊂ X` be an effective Cartier divisor. The pullback of `D` by `f` is defined
when the inverse-image closed subspace `D.inverseImageSubspace f ⊂ X'` is an effective
Cartier divisor. In that case the pullback is that inverse image, written `f^*D`
or `f⁻¹(D)`. -/

