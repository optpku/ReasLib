/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.BoundedOperation

/-!
# Boundedness from a contained translate

If a translate of a set lies in a bounded set, the original set is bounded.
The lemma applies to normed additive commutative groups and expresses
translation by `q` as pointwise addition of the singleton `{q}`.
-/

public section

open scoped Pointwise

/-- If the translate `{q} + C` lies in a bounded set `P` in `ℝ^n`, then `C` is bounded. -/
theorem Bornology.IsBounded.of_singleton_add_subset
    {n : ℕ} {q : Fin n → ℝ} {C P : Set (Fin n → ℝ)}
    (hsubset : ({q} + C) ⊆ P) (hP : Bornology.IsBounded P) :
    Bornology.IsBounded C := by
  refine (isBounded_sub hP (Bornology.isBounded_singleton (x := q))).subset ?_
  intro x hx
  have hqx : q + x ∈ P := hsubset (Set.add_mem_add (Set.mem_singleton q) hx)
  have hmem : (q + x) - q ∈ P - {q} := Set.sub_mem_sub hqx (Set.mem_singleton q)
  simpa [add_comm q x] using hmem
