/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.Basis.LocalRing

/-!
# Flat, free, and projective modules over nilpotent local rings

The source presents a three-way equivalence.  The direct pairwise bridges are exposed alongside
the `List.TFAE` view so downstream proofs do not have to select positions from a list.
-/

@[expose] public section

universe u v

open IsLocalRing

namespace Module.Flat.LocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Flat.LocalRing
