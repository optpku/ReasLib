/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Polynomial
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Multiplicity
public import ReasLib.RingTheory.Module.Support.Annihilator
public import ReasLib.RingTheory.Module.Support.FiniteLength
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert–Samuel invariants and module support

This module re-exports the Hilbert–Samuel polynomial constructions and the
multiplicity defined from the normalized leading coefficient. It also brings
together module Krull dimension, support, annihilators, and finite length for
studying these invariants over the quotient by a module's annihilator.
-/

@[expose] public section

universe u v

open scoped Pointwise

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ideal.HilbertSamuel
