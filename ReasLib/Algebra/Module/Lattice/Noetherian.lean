/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Lattices over Noetherian domains

This leaf extends Mathlib's `Submodule.IsLattice` API from principal ideal rings to Noetherian
domains.  The denominator-clearing lemmas need only a fraction field; Noetherianity enters only
when proving that the intersection of two lattices is finitely generated.
-/

@[expose] public section

open scoped Pointwise

universe u v w

namespace Submodule.IsLattice

variable {R : Type u} {K : Type v} {V : Type w}
variable [CommRing R] [Field K] [Algebra R K]
variable [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]

end Submodule.IsLattice
