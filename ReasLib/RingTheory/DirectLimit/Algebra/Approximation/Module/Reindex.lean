/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Module.Core
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Specialization
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Reindex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing finite-module approximations

This compatibility leaf retains the finite-type and finite-module data that a
generic `ModuleSystem.reindex` does not carry.  All directed module-system
data are owned by `ModuleSystem.reindex`.
-/

@[expose] public section

universe u v w x y z

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Module

variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Module

end Ring.DirectLimit.Algebra.Approximation
