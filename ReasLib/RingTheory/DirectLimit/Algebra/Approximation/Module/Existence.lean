/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Module.Core
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Tail.Core
public import ReasLib.RingTheory.DirectLimit.Module.FinitePresentation
public import ReasLib.RingTheory.DirectLimit.Module.Transport
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Existence of finite-module approximations

This leaf separates the module-descent step from the construction of a ring
approximation.  Once a finite-type approximation already has bijective stage
base-change maps, a finitely presented limiting module can be placed over that
same approximation.
-/

@[expose] public section

universe u v w x

namespace Ring.DirectLimit.Algebra.Approximation.Module

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S}

end Ring.DirectLimit.Algebra.Approximation.Module
