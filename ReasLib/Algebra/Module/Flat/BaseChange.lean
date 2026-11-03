/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness under scalar extension of a module

This module records preservation of flatness under scalar extension along flat maps and
detection of flatness after scalar extension along faithfully flat maps.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {S : Type v} [CommRing S] [Algebra R S]
variable {S' : Type w} [CommRing S'] [Algebra R S'] [Algebra S S']
variable [IsScalarTower R S S']
variable {M : Type x} [AddCommGroup M] [Module R M] [Module S M]
variable [IsScalarTower R S M]

end Module.Flat
