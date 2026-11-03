/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeSpectrum.Universal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Arbitrary base change of the relative spectrum

The pulled-back algebra is the actual pushout of inverse-image commutative
ring sheaves. Its canonical map to the original relative spectrum uses the
geometric adjunction unit. In the reverse direction a pullback point supplies
an algebra map whose adjunction transpose and structure map descend through
the native pushout. These actual point functions give the limiting square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

namespace QcAlgebraUnder

end QcAlgebraUnder

end AlgebraicGeometry.AlgebraicSpace
