/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Length
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Basic
public import ReasLib.RingTheory.Ideal.HilbertSamuel
public import ReasLib.RingTheory.Ideal.OfDefinition
public import ReasLib.RingTheory.LocalRing.Quotient

/-!
# Finiteness of Hilbert--Samuel Quotients

@stack 00K5
@stack 07DU

This file isolates the finiteness facts behind Hilbert--Samuel functions.  The
primary API is stated for an Artinian quotient; ideals of definition provide a
source-facing specialization in a Noetherian local ring.
-/

@[expose] public section

universe u v

namespace Ideal

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

variable [hLocal : IsLocalRing R] [hNoetherian : IsNoetherianRing R]
include hLocal hNoetherian

variable [hFinite : Module.Finite R M]
include hFinite

namespace HilbertSamuel

end HilbertSamuel

end Ideal
