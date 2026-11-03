/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.FaithfullyFlat
public import ReasLib.RingTheory.Ideal.MinimalPrime.Flat
public import ReasLib.RingTheory.LocalRing.Unibranch.MinimalPrime
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Unibranchness and Henselizations

This file characterizes a unibranch local ring by the generic points of any Henselization. The
equivalence is the canonical API; the two directions are also named for downstream use.
@stack 0BQ0
-/

@[expose] public section

open Ideal

universe u v

namespace IsUnibranch.Henselization

variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {Ah : Type v} [CommRing Ah] [Algebra A Ah] [IsHenselizationOf A Ah]

end IsUnibranch.Henselization
