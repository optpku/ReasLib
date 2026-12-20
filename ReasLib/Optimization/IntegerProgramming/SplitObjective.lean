/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron
public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.Optimality.LinearObjective

/-!
# Linear objectives on split hulls

A linear inequality valid on both branches of an integer split remains valid on
the convex hull of their union. When the branch and hull maxima are attained,
`SplitObjective.hullValue_eq_max_branchValues` identifies the hull optimum with
the larger of the two branch optima.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 9.5.
-/

public section

open scoped Matrix SplitHullNotation

namespace SplitObjective

variable {p : ℕ}

/-- The real objective value on the lower branch of a fixed integer split. An optimal
point on the branch identifies this conditional supremum with an attained value. -/
noncomputable abbrev lowerValue
    (P : Set (Fin p → ℝ))
    (c : Fin p → ℝ)
    (π : Fin p → ℤ)
    (π0 : ℤ) : ℝ :=
  linear_objective_value (split_branch_lower P π π0) c

/-- The real objective value on the upper branch of a fixed integer split. An optimal
point on the branch identifies this conditional supremum with an attained value. -/
noncomputable abbrev upperValue
    (P : Set (Fin p → ℝ))
    (c : Fin p → ℝ)
    (π : Fin p → ℤ)
    (π0 : ℤ) : ℝ :=
  linear_objective_value (split_branch_upper P π π0) c

/-- The real objective value on the split hull, the relaxation obtained by imposing
all split inequalities from the chosen disjunction. -/
noncomputable abbrev hullValue
    (P : Set (Fin p → ℝ))
    (c : Fin p → ℝ)
    (π : Fin p → ℤ)
    (π0 : ℤ) : ℝ :=
  linear_objective_value (P^(π, π0)) c

/-- A linear inequality valid on both branches of a split is valid on their convex hull. -/
lemma validOnHull_of_validOnBranches
    {P : Set (Fin p → ℝ)}
    {α : Fin p → ℝ}
    {β : ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    (hLower : is_valid_inequality (split_branch_lower P π π0) α β)
    (hUpper : is_valid_inequality (split_branch_upper P π π0) α β) :
    is_valid_inequality (P^(π, π0)) α β := by
  have hvalidUnion :
      is_valid_inequality
        (split_branch_lower P π π0 ∪ split_branch_upper P π π0)
        α β := by
    -- Check the two sides of the disjunction separately on the branch union.
    rw [is_valid_inequality_iff]
    intro x hx
    rcases hx with hx | hx
    · exact is_valid_inequality_iff.mp hLower hx
    · exact is_valid_inequality_iff.mp hUpper hx
  -- Extend validity on the branch union to its convex hull.
  simpa [split_hull] using
    (is_valid_inequality_convexHull_iff
      (S := split_branch_lower P π π0 ∪ split_branch_upper P π π0)
      (α := α) (β := β)).2 hvalidUnion

/-- If both split branches attain their maxima, every point in the split hull has
objective value at most the larger branch maximum. -/
lemma objective_le_max_of_mem_hull
    {P : Set (Fin p → ℝ)}
    {c x xMinus xPlus : Fin p → ℝ}
    {π : Fin p → ℤ}
    {π0 : ℤ}
    (hMinusOpt : IsNodeOptimalPoint (split_branch_lower P π π0) c xMinus)
    (hPlusOpt : IsNodeOptimalPoint (split_branch_upper P π π0) c xPlus)
    (hx : x ∈ P^(π, π0)) :
    c ⬝ᵥ x ≤ max (c ⬝ᵥ xMinus) (c ⬝ᵥ xPlus) := by
  have hLower :
      is_valid_inequality
        (split_branch_lower P π π0)
        c
        (max (c ⬝ᵥ xMinus) (c ⬝ᵥ xPlus)) := by
    -- The lower branch optimum bounds every lower-branch objective value.
    rw [is_valid_inequality_iff]
    intro y hy
    exact le_trans (hMinusOpt.objective_le hy) (le_max_left _ _)
  have hUpper :
      is_valid_inequality
        (split_branch_upper P π π0)
        c
        (max (c ⬝ᵥ xMinus) (c ⬝ᵥ xPlus)) := by
    -- The upper branch optimum gives the symmetric bound on the upper branch.
    rw [is_valid_inequality_iff]
    intro y hy
    exact le_trans (hPlusOpt.objective_le hy) (le_max_right _ _)
  -- Extend the common branch bound to the split hull.
  exact is_valid_inequality_iff.mp (validOnHull_of_validOnBranches hLower hUpper) hx

/-- Let `P` be a polyhedral LP relaxation whose optimizer `xBar` lies in the open
strip of the chosen split. If both branches and the split hull attain their maxima, the
split-hull value equals the maximum of the two branch values. -/
theorem hullValue_eq_max_branchValues
    (P : Set (Fin p → ℝ))
    (c xBar : Fin p → ℝ)
    (π : Fin p → ℤ)
    (π0 : ℤ)
    (hP : is_polyhedron P)
    (hBarOpt : IsNodeOptimalPoint P c xBar)
    (hxBarStrip : xBar ∈ split_strip π π0)
    (h_minus_opt :
      ∃ xMinus : Fin p → ℝ, IsNodeOptimalPoint (split_branch_lower P π π0) c xMinus)
    (h_plus_opt :
      ∃ xPlus : Fin p → ℝ, IsNodeOptimalPoint (split_branch_upper P π π0) c xPlus)
    (h_star_opt :
      ∃ xStar : Fin p → ℝ, IsNodeOptimalPoint (P^(π, π0)) c xStar) :
    hullValue P c π π0 =
      max
        (lowerValue P c π π0)
        (upperValue P c π π0) := by
  let _ := hP
  let _ := hBarOpt
  let _ := hxBarStrip
  obtain ⟨xMinus, hxMinus⟩ := h_minus_opt
  obtain ⟨xPlus, hxPlus⟩ := h_plus_opt
  obtain ⟨xStar, hxStar⟩ := h_star_opt
  have hMinusValue :
      lowerValue P c π π0 = c ⬝ᵥ xMinus := by
    -- Rewrite the lower-branch value to the chosen optimal witness.
    simpa [lowerValue] using
      IsNodeOptimalPoint.value_eq hxMinus
  have hPlusValue :
      upperValue P c π π0 = c ⬝ᵥ xPlus := by
    -- Rewrite the upper-branch value to the chosen optimal witness.
    simpa [upperValue] using
      IsNodeOptimalPoint.value_eq hxPlus
  have hStarValue :
      hullValue P c π π0 = c ⬝ᵥ xStar := by
    -- Rewrite the split-hull value to the split-hull optimal witness.
    simpa [hullValue] using
      IsNodeOptimalPoint.value_eq hxStar
  have hxMinusHull : xMinus ∈ P^(π, π0) := by
    -- Each branch witness belongs to the convex hull defining the split hull.
    rw [split_hull]
    exact subset_convexHull ℝ
      (split_branch_lower P π π0 ∪ split_branch_upper P π π0)
      (Or.inl hxMinus.mem)
  have hxPlusHull : xPlus ∈ P^(π, π0) := by
    -- The upper-branch witness enters the same convex hull through the right summand.
    rw [split_hull]
    exact subset_convexHull ℝ
      (split_branch_lower P π π0 ∪ split_branch_upper P π π0)
      (Or.inr hxPlus.mem)
  have hStarLe :
      c ⬝ᵥ xStar ≤ max (c ⬝ᵥ xMinus) (c ⬝ᵥ xPlus) := by
    -- The split-hull objective is bounded above by the better branch optimum.
    exact objective_le_max_of_mem_hull hxMinus hxPlus hxStar.mem
  have hMinusLeStar : c ⬝ᵥ xMinus ≤ c ⬝ᵥ xStar := by
    -- The split-hull optimum dominates every point already lying in the split hull.
    exact hxStar.objective_le hxMinusHull
  have hPlusLeStar : c ⬝ᵥ xPlus ≤ c ⬝ᵥ xStar := by
    exact hxStar.objective_le hxPlusHull
  calc
    hullValue P c π π0 = c ⬝ᵥ xStar := hStarValue
    _ = max (c ⬝ᵥ xMinus) (c ⬝ᵥ xPlus) := by
      apply le_antisymm
      · exact hStarLe
      · exact max_le hMinusLeStar hPlusLeStar
    _ = max
          (lowerValue P c π π0)
          (upperValue P c π π0) := by
      rw [hMinusValue.symm, hPlusValue.symm]

end SplitObjective
