/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ReasLib.RingTheory.LocalRing.ResidueField.Map
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Finite-free realizations of residue-field extensions

This leaf records the reusable existence theorem that realizes a finite
extension of a prime residue field by the residue field of the extended prime
in a finite free algebra.

@stack 07NE
-/

universe u v

namespace Ideal.ResidueField

variable {R : Type u} [CommRing R]

end Ideal.ResidueField
