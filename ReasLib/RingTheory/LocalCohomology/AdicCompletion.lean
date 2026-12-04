/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import ReasLib.RingTheory.AdicCompletion.FiniteModule
public import ReasLib.RingTheory.AdicCompletion.Noetherian
public import ReasLib.RingTheory.Catenary.Universally
public import ReasLib.RingTheory.FormalFiber.PRing
public import ReasLib.RingTheory.FormalFiber.Serre
public import ReasLib.RingTheory.LocalCohomology.Cutoff

/-!
# Adic completion and local cohomology

This module re-exports results on adic completion of local rings, tensor
product descriptions of module completions, and Noetherianity of completions.
It also exposes universal catenarity, properties of formal fibers including
Serre's condition `(S_n)`, and the depth–dimension cutoff for local cohomology.
-/

@[expose] public section

open IsLocalRing
open scoped ENat

universe u v

namespace Module.LocalCohomology

variable {A : Type u} [CommRing A] [IsLocalRing A]
  [UniversallyCatenaryRing.{u, u} A]
variable (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M]

end Module.LocalCohomology
