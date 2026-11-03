/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.RingTheory.DiscreteValuationRing.Characterization
public import ReasLib.RingTheory.Henselian.Henselization.KrullDimension
public import ReasLib.RingTheory.Henselian.Henselization.Regular
import Mathlib.Tactic.CrossRefAttribute

/-!
# Discrete valuation rings and henselization

The discrete valuation ring property is invariant under henselization and
strict henselization of a Noetherian local ring.

@stack 0AP3
-/

@[expose] public section

universe u v w

namespace IsHenselizationOf

variable {R : Type u} {Rh : Type v} {Rsh : Type w}
variable [CommRing R] [IsLocalRing R]
variable [CommRing Rh] [Algebra R Rh] [IsHenselizationOf R Rh]
variable [CommRing Rsh] [Algebra R Rsh] [IsStrictHenselizationOf R Rsh]

end IsHenselizationOf
