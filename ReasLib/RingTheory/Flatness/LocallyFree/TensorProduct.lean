/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.RingTheory.Flatness.LocallyFree

/-!
# Imports for tensor products and locally free modules

This module re-exports the basic construction of tensor products of modules over
commutative semirings and the definitions of local freeness. These include finite
local freeness and finite local freeness of a specified rank, both expressed using
localization on a standard open cover of the prime spectrum.
-/

@[expose] public section

open TensorProduct

universe u v w

variable {R : Type u} {M : Type v} {N : Type w}
variable [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

namespace Module.FiniteLocallyFree

end Module.FiniteLocallyFree

namespace Module.FiniteLocallyFreeOfRank

end Module.FiniteLocallyFreeOfRank
