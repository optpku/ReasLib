/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Function.Pointwise
public import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration

/-!
# Restricting a closed convex function to a polyhedron

Adding the extended-real indicator of a polyhedron keeps the original
function values on the feasible set and assigns positive infinity
outside it. The resulting function is closed, proper, and convex when
the original function is closed, proper, and convex and is finite at
some feasible point.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 27.
-/

public section

open scoped BigOperators

/-- The indicator extension `x ↦ h x + δ_C(x)` is closed and proper
once `C` is polyhedral and there is a feasible point where `h` is finite. -/
theorem ERealFunction.closedProper_add_extendedIndicator_of_polyhedral
    {n : ℕ} (h : (Fin n → ℝ) → EReal) (C : Set (Fin n → ℝ))
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    (hCne : Set.Nonempty C) (hCpoly : IsPolyhedralConvexSet n C)
    {x0 : Fin n → ℝ} (hx0C : x0 ∈ C) (hx0Top : h x0 < (⊤ : EReal)) :
    let g : (Fin n → ℝ) → EReal := fun x ↦ h x + extendedIndicator C x
    ERealFunction.ClosedConvexFunction g ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g := by
  let g : (Fin n → ℝ) → EReal := fun x ↦ h x + extendedIndicator C x
  let fTwo : Fin 2 → (Fin n → ℝ) → EReal :=
    fun i ↦ Fin.cases h (fun _ ↦ extendedIndicator C) i
  have hIndicatorClosed : ERealFunction.ClosedConvexFunction (extendedIndicator C) :=
    ERealFunction.closedConvexFunction_extendedIndicator hCpoly.closed_finite_faces.1 hCpoly.convex
  have hIndicatorProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (extendedIndicator C) :=
    properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty hCpoly.convex hCne
  have hclosedTwo : ∀ i : Fin 2, ERealFunction.ClosedConvexFunction (fTwo i) := by
    intro i
    fin_cases i
    · simpa [fTwo] using hclosed
    · exact hIndicatorClosed
  have hproperTwo : ∀ i : Fin 2,
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTwo i) := by
    intro i
    fin_cases i
    · simpa [fTwo] using hproper
    · exact hIndicatorProper
  have hsum : (fun z ↦ ∑ i : Fin 2, fTwo i z) = g := by
    funext z
    rw [Fin.sum_univ_two]
    rfl
  have hgClosed : ERealFunction.ClosedConvexFunction g := by
    rw [← hsum]
    exact closedConvexFunction_sum_of_closed hclosedTwo hproperTwo
  have hx0gTop : g x0 < (⊤ : EReal) := by
    simpa [g, extendedIndicator_of_mem hx0C] using hx0Top
  have hsumTop : (∑ i : Fin 2, fTwo i x0) < (⊤ : EReal) :=
    (congrFun hsum x0).symm ▸ hx0gTop
  have hgProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g := by
    rw [← hsum]
    exact properConvexFunctionOn_sum_of_exists_ne_top hproperTwo
      ⟨x0, lt_top_iff_ne_top.mp hsumTop⟩
  exact ⟨hgClosed, hgProper⟩
