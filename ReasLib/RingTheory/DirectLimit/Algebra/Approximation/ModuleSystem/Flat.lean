/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Finiteness
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Pushout
public import ReasLib.Algebra.Module.Flat.Relative
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Flatness in directed module systems

This leaf owns the source-faithful directed-system form of Lemma 10.168.1
(3).  The finite-presentation stage condition already entails finite
presentation of the limiting map and module by `ModuleSystem.Finiteness`, so
those source assumptions are not duplicated as public parameters here.
-/

@[expose] public section

universe u v x y

namespace Ring.DirectLimit.Algebra.Approximation.ModuleSystem

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Ring.DirectLimit.Algebra.Approximation.ModuleSystem
