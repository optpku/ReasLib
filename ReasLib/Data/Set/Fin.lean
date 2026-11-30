module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
import Batteries.Data.Fin.Lemmas

/-- The intersection of two sets indexed by `Fin 2` is their binary intersection. -/
public theorem iInter_fin_two_eq_inter {α : Type*} (D : Fin 2 → Set α) :
    (⋂ i, D i) = D 0 ∩ D 1 := by
  ext x
  simp only [Set.mem_iInter, Fin.forall_fin_two, Set.mem_inter_iff]
