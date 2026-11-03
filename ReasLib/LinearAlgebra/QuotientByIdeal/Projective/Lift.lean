/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.Finiteness.Projective

/-!
# Projective modules across nilpotent quotient rings

This leaf owns the existence theorems for lifting projective modules from a quotient ring.  They
are stated directly in terms of the quotient module `Pbar ⧸ I Pbar`, independently of a chosen
free cover or idempotent presentation.
-/

@[expose] public section

universe u v

namespace Module.Projective

section General

variable {R : Type u} [Ring R]
variable {I : Ideal R} [I.IsTwoSided]
variable {Pbar : Type v} [AddCommGroup Pbar] [Module (R ⧸ I) Pbar]

end General

section Commutative

variable {R : Type u} [CommRing R]
variable {I : Ideal R}
variable {Pbar : Type v} [AddCommGroup Pbar] [Module (R ⧸ I) Pbar]

end Commutative

end Module.Projective
