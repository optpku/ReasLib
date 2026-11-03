/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.AdicCompletion.Map
public import ReasLib.RingTheory.Smooth.Adic.Basic

@[expose] public section

/-!
# Adic Formal Smoothness and Completion

@stack 07ED
-/

universe u v

namespace RingHom

section

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S]

namespace AdicContinuous

end AdicContinuous

end

end RingHom
