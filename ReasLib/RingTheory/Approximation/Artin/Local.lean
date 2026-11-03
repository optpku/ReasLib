/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.Congruence
public import ReasLib.RingTheory.MvPolynomial.Solution
public import ReasLib.RingTheory.Regular.GRing
import ReasLib.RingTheory.Smooth.Henselian

@[expose] public section

/-!
# Local Artin approximation

This leaf specializes Artin approximation to the maximal-ideal completion of
a henselian local ring.  Regularity of that one completion map is the core
hypothesis; the G-ring theorem is a separate bridge.
-/

open IsLocalRing MvPolynomial

universe u w x

namespace HenselianLocalRing.ArtinApproximation

end HenselianLocalRing.ArtinApproximation
