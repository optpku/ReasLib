/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.FittingIdeal.FinitePresentation
public import ReasLib.RingTheory.FittingIdeal.Support

/-!
# Support of finitely presented modules

The zeroth Fitting ideal presents the support as a closed subset. Finite
presentation makes that ideal finitely generated, so the complementary open
is compact.

@stack 051B
-/

@[expose] public section

universe u v

namespace Module

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module
