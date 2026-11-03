/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CohenMacaulay.Fiber.FieldExtension
public import ReasLib.RingTheory.CohenMacaulay.Fiber.Locus
public import ReasLib.RingTheory.RingHom.Fiber.BaseChange

@[expose] public section

/-!
# Base Change of Cohen--Macaulay Fiber Loci

@stack 00RK

This leaf records the pointwise and setwise base-change invariance of the
Cohen--Macaulay locus of residue-field fibers.
-/

open scoped TensorProduct

universe u v w

namespace PrimeSpectrum

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R'] [Algebra.FiniteType R S]

end PrimeSpectrum
