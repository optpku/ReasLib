/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.Modification.BaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace.IdealSheaf

universe u

/- Good-triple modifications before and after pullback determine a unique comparison
morphism over the original scheme. -/

/- Lemma 38.43.8 (1): the comparison morphism identifies `Y'` with the strict transform
of `Y` along `b`, compatibly with both projections. -/

/- Lemma 38.43.8 (2): derived ideal-sheaf η after pullback along `c ≫ h` agrees,
up to isomorphism, with the pullback along the comparison morphism of the η-object on
the modification `X'`. -/

/- Lemma 38.43.8 (3): when the pulled-back triple on `Y` is already good, derived η
commutes up to isomorphism with pullback along its factorization through `b`. -/

