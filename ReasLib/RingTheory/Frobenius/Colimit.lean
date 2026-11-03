/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.RingTheory.Seminormal.Perfect

/-!
# Frobenius colimits of rings

This module constructs the sequential colimit of a commutative `ZMod p`-algebra under
Frobenius, together with its canonical maps and ring-theoretic properties.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace Ring.FrobeniusColimit

end Ring.FrobeniusColimit
