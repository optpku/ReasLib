/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.BaseChange
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Pushout.FinitePresentation
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finiteness at the limit of a directed module system

The base-change fields of `ModuleSystem` turn a finitely presented stage into
finitely presented limiting ring and module data.  The per-stage lemmas are
the fine-grained API; the `hasFinitePresentation` consequences provide the
common source-facing package.
-/

@[expose] public section

universe u v x

namespace Ring.DirectLimit.Algebra.Approximation.ModuleSystem

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Ring.DirectLimit.Algebra.Approximation.ModuleSystem
