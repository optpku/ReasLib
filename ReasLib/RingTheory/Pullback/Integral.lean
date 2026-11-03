/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Integral
public import ReasLib.RingTheory.Pullback.Surjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Integral maps in surjective ring pullbacks

The projection from a surjective ring pullback to the base-changed factor is integral whenever
the original map to the common target is integral.

@stack 0E1S
-/

@[expose] public section

universe u

noncomputable section

namespace SurjectiveRingPullbackSituation

variable {B A A' : Type u} [CommRing B] [CommRing A] [CommRing A']

end SurjectiveRingPullbackSituation
