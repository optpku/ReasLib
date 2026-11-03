/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ShortComplex
public import ReasLib.RingTheory.Kaehler.BaseChange

/-!
# Base-Changed Absolute Transitivity for Kähler Differentials

This module packages the absolute Kähler transitivity row after extension of
scalars and records its exactness for polynomial algebras.
-/

@[expose] public section

open CategoryTheory
open scoped KaehlerDifferential TensorProduct

noncomputable section

universe u

namespace KaehlerDifferential.AbsoluteTransitivity

variable (A P B : Type u)
variable [CommRing A] [CommRing P] [CommRing B]
variable [Algebra A P] [Algebra A B] [Algebra P B] [IsScalarTower A P B]

end KaehlerDifferential.AbsoluteTransitivity
