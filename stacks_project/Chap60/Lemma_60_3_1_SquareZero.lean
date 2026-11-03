/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.TrivSqZeroExt

@[expose] public section

#check (DividedPowers.TrivSqZeroExt.ideal :
  ∀ {A : Type _} [CommRing A] (M : Type _) [AddCommGroup M] [Module A M]
    [Module Aᵐᵒᵖ M] [IsCentralScalar A M], Ideal A → Ideal (TrivSqZeroExt A M))

#check (DividedPowers.TrivSqZeroExt.dpowPred :
  ∀ {A : Type _} [CommRing A] {I : Ideal A} (gamma : DividedPowers I)
    (n : ℕ) (x : A), A)

