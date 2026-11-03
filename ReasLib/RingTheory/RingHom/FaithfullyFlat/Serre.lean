/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition

/-!
# Serre Conditions Along Faithfully Flat Maps

The two ring-level Serre conditions descend along faithfully flat maps.  They
are kept together because their common input and namespace form one coherent
API, while remaining independent of the Chapter 10 proof routes.
-/

@[expose] public section

namespace RingHom.FaithfullyFlat

universe u v

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {k : ℕ}

end RingHom.FaithfullyFlat
