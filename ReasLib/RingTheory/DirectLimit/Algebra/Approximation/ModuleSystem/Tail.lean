/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Core
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Tail.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cofinal tails of directed module systems

This leaf owns restriction of a generic directed module system to a cofinal
tail.  It does not require finite-type or finite-module data; the latter are
preserved by the compatibility constructor in `Approximation.Module.Tail`.
Base-change map computations live in `ModuleSystem.Tail.BaseChange`.
-/

@[expose] public section

universe u v x y

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.ModuleSystem

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Ring.DirectLimit.Algebra.Approximation.ModuleSystem
