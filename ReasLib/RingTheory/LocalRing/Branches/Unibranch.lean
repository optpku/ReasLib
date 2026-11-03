/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.SeparableDegree
public import ReasLib.Data.Set.Card
public import ReasLib.RingTheory.Ideal.MinimalPrime.Cardinality
public import ReasLib.RingTheory.LocalRing.Branches
public import ReasLib.RingTheory.LocalRing.Unibranch.Henselization
public import ReasLib.RingTheory.LocalRing.Unibranch.StrictHenselization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Branch numbers and unibranch local rings

This file gives the qualitative and normalization formulas for the branch invariants. The
Henselization and strict Henselization remain explicit inputs, while their universes are
independent of the base ring.

@stack 0C37
-/

@[expose] public section

open Ideal
open scoped Unibranch

universe u v

namespace BranchNumber

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {Ah : Type v} [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

end BranchNumber

namespace GeometricBranchNumber

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {Ash : Type v} [CommRing Ash] [Algebra A Ash] [IsStrictHenselizationOf A Ash]

end GeometricBranchNumber
