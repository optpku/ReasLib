/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Topology.Adic.Continuity

@[expose] public section

/-!
# Maps induced on adic completions

This file owns the finite quotient maps and the map on completions induced by
an adically continuous ring homomorphism.  It is independent of smoothness
hypotheses and of ambient topology instances.

@stack 07ED
-/

open scoped Topology

noncomputable section

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

open AdicCompletion Ideal.Quotient

namespace AdicContinuous

end AdicContinuous

end RingHom
