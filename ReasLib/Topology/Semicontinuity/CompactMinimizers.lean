/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Compact sets of global minimizers

A lower semicontinuous function with values in a linear order has a nonempty
compact set of global minimizers whenever one of its sublevel sets is nonempty
and compact. A minimum on that sublevel set is global, and the set of all
minimizers is the closed sublevel set at the attained minimum value.
-/

public section
open Set

/-- A nonempty compact sublevel gives a nonempty compact set of global minimizers. -/
theorem LowerSemicontinuous.nonempty_isCompact_isMinOn_of_isCompact_sublevel
    {E F : Type*} [TopologicalSpace E] [LinearOrder F]
    {f : E → F} (hf : LowerSemicontinuous f) {r : F}
    (hne : (f ⁻¹' Iic r).Nonempty) (hcompact : IsCompact (f ⁻¹' Iic r)) :
    {x | IsMinOn f univ x}.Nonempty ∧ IsCompact {x | IsMinOn f univ x} := by
  obtain ⟨a,ha,hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hcompact (hf.lowerSemicontinuousOn _)
  have hglobal : IsMinOn f univ a := by
    intro y _
    by_cases hy : f y ≤ r
    · exact hmin hy
    · exact ha.trans (le_of_lt (lt_of_not_ge hy))
  refine ⟨⟨a,hglobal⟩, ?_⟩
  have heq : {x | IsMinOn f univ x} = f ⁻¹' Iic (f a) := by
    ext x
    constructor
    · intro hx; exact hx (mem_univ a)
    · intro hx y _; exact hx.trans (hglobal (mem_univ y))
  rw [heq]
  exact hcompact.of_isClosed_subset (hf.isClosed_preimage (f a))
    (fun x hx => hx.trans ha)
