/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.IdealPowerProjectivity
import StacksCheckRecall

/-!
# Lemma 15.85.10

The source TFAE is owned by the canonical two-term ideal-power projectivity API.  The chapter
entry retains the exact source tag and direct checks for both the general and Noetherian finite
forms.

@stack 0G9K
-/

@[expose] public section

open CategoryTheory
open PrimeSpectrum
open scoped PrimeSpectrum

universe u

