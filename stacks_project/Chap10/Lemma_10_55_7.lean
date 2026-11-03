/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Length.Local
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.55.7

The length isomorphism for the finite-module Grothendieck group of an Artinian local ring is
recalled from its ReasLib owner.

@stack 00JI
-/

/- Lemma 10.55.7: for an Artinian local ring `R`, the composition-length map
`ModuleCat.K0.finiteLength R : ModuleCat.K0.finite R →+ ℤ` is an isomorphism. -/

/- The corresponding canonical additive equivalence has inverse given by virtual multiples of the
residue-field class. -/

