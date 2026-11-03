/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.Congruence
public import ReasLib.RingTheory.Henselian.PairHenselization.GRing
public import ReasLib.RingTheory.MvPolynomial.Solution
import ReasLib.RingTheory.Smooth.Henselian

@[expose] public section

/-!
# Artin approximation for henselian pairs

The core approximation theorem assumes regularity of the relevant adic
completion map.  G-rings and pair henselizations enter only through reusable
bridges supplying that regularity.
-/

open MvPolynomial

universe u v w x

namespace HenselianRing.ArtinApproximation

end HenselianRing.ArtinApproximation
