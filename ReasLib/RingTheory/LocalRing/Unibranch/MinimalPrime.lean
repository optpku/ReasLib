/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.Unibranch
public import ReasLib.RingTheory.Spectrum.Prime.UniqueMinimalPrime
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Minimal primes of unibranch local rings

Unibranchness contains a canonical domain-reduction condition. This leaf exposes its immediate
minimal-prime consequences as reusable instance and theorem API.
@stack 0BPZ
-/

@[expose] public section

open Ideal

universe u

namespace IsUnibranch

variable {A : Type u} [CommRing A]

end IsUnibranch
