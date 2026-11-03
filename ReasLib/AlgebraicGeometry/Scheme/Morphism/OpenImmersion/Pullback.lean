/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.RingTheory.Pullback.LocalizationAway
import Mathlib.Tactic.CrossRefAttribute

/-!
# Open immersions induced by cartesian squares of rings

This file relates cartesian squares of commutative rings to open immersions obtained by
restricting morphisms between affine spectra.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

namespace CategoryTheory.IsPullback

end CategoryTheory.IsPullback
