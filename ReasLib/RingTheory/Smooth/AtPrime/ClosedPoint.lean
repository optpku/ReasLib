/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.AtPrime.Locality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Smoothness at the closed point

For a local target, its closed point detects global smoothness. This is the single-point form of
the target-locality criterion for smoothness.
@stack 0DQ1
-/

@[expose] public section

universe u v

namespace Algebra.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Smooth
