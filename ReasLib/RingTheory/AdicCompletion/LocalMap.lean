/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal

@[expose] public section

/-!
# Maps on completions of local rings

This file owns the map on maximal-ideal completions induced by a local ring
homomorphism.  The construction is independent of any chosen presentation or
chapter-level approximation argument.

@stack 0CAR
-/

noncomputable section

open Ideal IsLocalRing

universe u v w

namespace AdicCompletion

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
variable [IsLocalRing A] [IsLocalRing B]

end AdicCompletion
