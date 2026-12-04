/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import ReasLib.FieldTheory.Frobenius.Subfield
public import ReasLib.RingTheory.Excellent

/-!
# Adic completion and excellence

This module re-exports adic completion as an algebra, étale algebras, and the definitions of
regular local rings, residue fields, and excellent and quasi-excellent rings. It also re-exports
ring characteristic, finite-dimensionality, and the Frobenius subfield of `p`-th powers.
-/

@[expose] public section

universe u

open IsLocalRing

namespace AdicCompletion

end AdicCompletion
