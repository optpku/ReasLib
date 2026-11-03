/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Core
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Reindex.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing directed module systems

This leaf owns pullback of a generic directed module system along an order
isomorphism.  The construction preserves the underlying ring approximation
and all module-system data without assuming finite-type or finite-module
conditions.  Base-change computations live in `ModuleSystem.Reindex.BaseChange`.
-/

@[expose] public section

universe u v x y z

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.ModuleSystem

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Ring.DirectLimit.Algebra.Approximation.ModuleSystem
