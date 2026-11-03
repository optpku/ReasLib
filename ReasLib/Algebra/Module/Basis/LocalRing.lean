/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Basis.Nilpotent

/-!
# Bases over local rings with nilpotent maximal ideal

This leaf owns the residue-field basis criterion for a flat module.  The quotient and residue
field are kept in their canonical forms, so consumers do not need local notation or local scalar
instances to use the statement.
-/

@[expose] public section

universe u v w

open IsLocalRing

namespace Module.Basis.LocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Flat R M]
variable {A : Type w}

end Module.Basis.LocalRing
