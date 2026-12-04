/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Unramified.Basic
public import ReasLib.FieldTheory.Frobenius.Subfield

/-!
# Adic completion and formal unramifiedness

This module re-exports adic completion as an algebra, formal unramifiedness,
and the residue fields of local rings. It also makes available the definitions
of Noetherian rings, finite-dimensional vector spaces, and characteristic,
together with the Frobenius subfield of `p`-th powers.
-/

@[expose] public section

universe u

open IsLocalRing

namespace AdicCompletion

end AdicCompletion
