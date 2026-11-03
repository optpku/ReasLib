/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.AtPrime.Congruence
public import ReasLib.RingTheory.Etale.Neighborhood.Completion
public import ReasLib.RingTheory.MvPolynomial.Solution

@[expose] public section

/-!
# Exact approximation at a prime

This leaf owns exact approximation in an etale neighborhood after
transporting a formal solution to the completed local ring at the selected
point.  Existence under regularity hypotheses is kept in a separate leaf.
-/

open MvPolynomial

universe u v w x

namespace PrimeSpectrum.ArtinApproximation

namespace AtPrime

end AtPrime

end PrimeSpectrum.ArtinApproximation
