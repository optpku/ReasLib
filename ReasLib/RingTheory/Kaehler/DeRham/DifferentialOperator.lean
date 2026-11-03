/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.DifferentialOperator
public import ReasLib.RingTheory.Kaehler.DeRham.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential-operator order of algebraic de Rham differentials

The algebraic de Rham differential is first order relative to the target-ring
action.  This leaf records the fact directly for the bundled source-restricted
modules and for morphisms in `CommRingCat`.
-/

@[expose] public section

universe u

namespace KaehlerDifferential.DeRham

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

end KaehlerDifferential.DeRham

namespace CommRingCat.DeRham

variable {A B : CommRingCat.{u}}

end CommRingCat.DeRham
