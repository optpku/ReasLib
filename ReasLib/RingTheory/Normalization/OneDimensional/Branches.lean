/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.Branches
public import ReasLib.RingTheory.Henselian.StrictHenselization
public import ReasLib.RingTheory.LocalRing.Branches
public import ReasLib.RingTheory.LocalRing.Wedge.StrictHenselianDvr
public import ReasLib.RingTheory.Normalization.OneDimensional.DeltaInvariant
public import ReasLib.RingTheory.PowerSeries.Multicross

/-!
# Branch bounds from normalization delta invariants

This leaf compares the normalization delta invariant with minimal-prime branch
counts in reduced Nagata one-dimensional local rings and records its wedge
rigidity case.
-/

@[expose] public section

open IsLocalRing

universe u v w

namespace Normalization.OneDimensional

namespace StrictHenselian

variable {A : Type u}
variable [CommRing A] [StrictHenselianLocalRing A] [NagataRing A] [IsReduced A]

end StrictHenselian

namespace StrictHenselization

variable {A : Type u} {Ash : Type v}
variable [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]
variable [CommRing Ash] [Algebra A Ash] [IsStrictHenselizationOf A Ash]

end StrictHenselization

section

variable {k : Type u} [Field k] [IsSepClosed k]
variable {A : Type v} [CommRing A] [IsLocalRing A] [NagataRing A] [IsReduced A]
variable [Algebra k A]
variable {Ah : Type w} [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

end

end Normalization.OneDimensional
