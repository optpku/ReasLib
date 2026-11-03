/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Finite.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import ReasLib.RingTheory.Completion.PolynomialLocalization
import StacksCheckRecall

@[expose] public section

open IsLocalRing

universe u

/- 98.10.1.1: if a finite-variable polynomial map is surjective modulo the square
of the maximal ideal, its induced map from the completed localization is surjective. -/

