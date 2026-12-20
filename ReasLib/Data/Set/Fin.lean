/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
import Batteries.Data.Fin.Lemmas

/-!
# Intersections indexed by two elements

For a family of sets indexed by `Fin 2`, its indexed intersection
equals the binary intersection of the sets at indices zero and one.
This lets the finite-family intersection formulas for convex sets
specialize to the intersection of two sets.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 6.
-/

/-- The intersection of two sets indexed by `Fin 2` is their binary intersection. -/
public theorem iInter_fin_two_eq_inter {α : Type*} (D : Fin 2 → Set α) :
    (⋂ i, D i) = D 0 ∩ D 1 := by
  ext x
  simp only [Set.mem_iInter, Fin.forall_fin_two, Set.mem_inter_iff]
