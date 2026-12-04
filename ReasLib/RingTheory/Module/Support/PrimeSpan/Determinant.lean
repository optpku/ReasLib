/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.FiniteLength.Determinant
public import ReasLib.RingTheory.Module.Support.PrimeSpan
public import Mathlib.RingTheory.Localization.Module

/-!
# Finite-length determinants and prime localization

This module reexports the determinant-space construction for a finite-length
module over a local ring. The construction uses symbols over the residue field
with relations for dependent entries, unit changes, and admissible adjacent
swaps. The module also reexports prime-span and module localization imports.
-/

@[expose] public section

noncomputable section

universe u v w

namespace Module.PrimeSpan

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

end Module.PrimeSpan
