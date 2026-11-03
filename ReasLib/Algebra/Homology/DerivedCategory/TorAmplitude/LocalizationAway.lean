/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Localization.Away
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-amplitude detected by a principal localization

The lower-bound gluing theorem is stated independently of the degree-zero
flat-module presentation.  This keeps localization, quotient, and flatness
bridges available as separate downstream ingredients.

@stack 066N
@stack 0H85
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R]

/- The finite-cover form is kept in the Tor-amplitude owner so chapter entries do not depend on
one another for a reusable localization criterion. -/

/- Proof strategy: for each degree-zero tensor test and each degree outside `[a, b]`, localize
its homology module at every `f i`; the unit-ideal cover hypothesis reflects simultaneous
vanishing back to the original module. -/

/- Proof strategy: use the principal localization/quotient gluing triangle for each tensor test;
the two assumed lower bounds and the t-structure two-out-of-three theorem give the lower bound
over `R`. -/

/- Proof strategy: obtain the lower endpoint from
`HasTorAmplitudeGE.of_localizationAway_of_quotient`, turn `hM` into the upper Tor-amplitude bound,
and combine both endpoints. -/

/- Proof strategy: translate both local flat-degree hypotheses to zero-width Tor-amplitude,
apply `HasTorAmplitudeIn.of_isLE_of_localizationAway_of_quotient` with `a = b = n`, and translate
the resulting interval back with `hasTorAmplitudeIn_self_iff_isFlatInDegree`. -/

end CategoryTheory.DerivedCategory
