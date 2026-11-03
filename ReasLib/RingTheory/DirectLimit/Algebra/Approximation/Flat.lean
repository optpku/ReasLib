/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Flat
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Specialization
public import ReasLib.Algebra.Module.Flat.Relative
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness in directed finite-module approximations

This leaf contains the flatness consequences of a directed finite-module
approximation.  The source-faithful arbitrary-system result is owned by
`Approximation.ModuleSystem.Flat`; this leaf only specializes it along
`Module.toSystem`.
-/

@[expose] public section

universe u v w x

namespace Ring.DirectLimit.Algebra.Approximation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace Module

variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Module

end Ring.DirectLimit.Algebra.Approximation
