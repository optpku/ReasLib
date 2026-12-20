/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ProperFunctionOn
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

/-!
# Indicators under precomposition

Precomposing an extended-real indicator with a map gives the indicator
of the preimage. For a convex set in real coordinate space, a point in
its Euclidean relative interior witnesses nonemptiness and thus
properness of the convex indicator.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

/-- Pulling an extended indicator back along any map gives the indicator of the preimage. -/
theorem extendedIndicator_comp {α β : Type*} (u : α → β) (C : Set β) :
    (fun x => extendedIndicator C (u x)) = extendedIndicator (u ⁻¹' C) := by
  funext x
  by_cases hx : u x ∈ C
  · exact (extendedIndicator_of_mem hx).trans (extendedIndicator_of_mem (Set.mem_preimage.mpr hx)).symm
  · exact (extendedIndicator_of_not_mem hx).trans (extendedIndicator_of_not_mem
      (show x ∉ u ⁻¹' C from hx)).symm

/-- A point of the relative interior gives properness of a convex set's indicator. -/
theorem properConvexFunctionOn_extendedIndicator_of_mem_ri {m : ℕ} {C : Set (Fin m → ℝ)}
    (hC : Convex ℝ C) {y : EuclideanSpace ℝ (Fin m)}
    (hy : y ∈ euclideanRelativeInterior m (WithLp.ofLp ⁻¹' C)) :
    ProperConvexFunctionOn Set.univ (extendedIndicator C) :=
  properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hC
    ⟨WithLp.ofLp y, (euclideanRelativeInterior_subset_closure m _).1 hy⟩
