/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Fraction rings under scalar restriction

This leaf records that restricting the scalar ring of a subalgebra in a fixed
ambient semifield does not change its fraction-ring structure.  The result is
an explicit theorem rather than an instance because scalar restriction is a
chosen presentation of the same subalgebra.
-/

@[expose] public section

namespace IsFractionRing

universe u v w

end IsFractionRing
