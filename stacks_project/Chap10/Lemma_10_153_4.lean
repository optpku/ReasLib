/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Finite
public import ReasLib.RingTheory.Henselian.QuasiFinite
public import ReasLib.RingTheory.LocalRing.Finite
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.153.4

@stack 04GH

Lemma 10.153.4 is recalled through the neutral finite-product and primewise
quasi-finite localization owners.  The source-specific `PrimeSpectrum`
packaging is not a new mathematical owner: the reusable API works directly
with a prime ideal and its canonical localization.
-/

/- Lemma 10.153.4, tag `04GH`: finite algebras over henselian local rings
split into finite henselian-local factors, and quasi-finite points above the
closed point become henselian and module-finite after localization. -/
@[stacks 04GH "(1) finite product decomposition data"]
#check @HenselianLocalRing.FiniteProduct

