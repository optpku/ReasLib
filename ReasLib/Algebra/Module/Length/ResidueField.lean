/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Length of modules supported at one maximal ideal

This leaf owns the residue-field description of a module annihilated by a maximal ideal.
`Module.IsTorsionBySet` is the canonical input: it records the scalar action directly and supplies
the quotient-ring module structure without making that derived instance part of every theorem.

@stack 00IY
-/

@[expose] public section

universe u v

namespace Module

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable {m : Ideal R}

variable [m.IsMaximal]

end Module
