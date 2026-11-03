/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Spectrum.Prime.Jacobson.FiniteType
import StacksCheckRecall

@[expose] public section

/-!
# Proposition 10.35.19

@stack 00GB

The canonical owners are `isJacobsonRing_of_finiteType` and the ReasLib finite-type
closed-point API in `PrimeSpectrum`.
-/

/- Proposition 10.35.19 (1): a finite type algebra over a Jacobson ring is Jacobson. -/
@[stacks 00GB "(1)"]
#check @isJacobsonRing_of_finiteType

