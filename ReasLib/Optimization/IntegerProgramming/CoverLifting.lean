/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
-/

module

public import ReasLib.Analysis.Convex.Polyhedral
public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Optimization.IntegerProgramming.ZeroOneKnapsackPolytope

/-!
# Lifted cover inequalities for binary knapsack

A lifted cover inequality gives coefficient `1` to the variables in a cover, assigns
lifting coefficients to the remaining variables, and keeps the cover right-hand side.
The module describes its tight face and the sets of valid and facet-defining liftings.
These descriptions are invariant under permutations of the knapsack coordinates.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Sections 7.1 and 7.2.
-/

@[expose] public section

open scoped BigOperators Matrix

section CoverLifting

variable {n : ℕ}

/-- The coefficient vector of the lifted cover inequality determined by the cover `C` and the
lifting coefficients `α` on `N \ C`. -/
def lifted_cover_inequality_coeff
    (C : Finset (Fin n)) (α : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ if j ∈ C then 1 else α j

/-- Evaluating `lifted_cover_inequality_coeff C α` recovers the usual piecewise formula with
coefficient `1` on `C` and coefficient `α j` off `C`. -/
theorem lifted_cover_inequality_coeff_apply
    (C : Finset (Fin n)) (α : Fin n → ℝ) (j : Fin n) :
    lifted_cover_inequality_coeff C α j = if j ∈ C then 1 else α j := by
  rfl

/-- On the cover `C`, the lifted cover coefficient equals `1`. -/
@[simp] theorem lifted_cover_inequality_coeff_of_mem
    {C : Finset (Fin n)} {α : Fin n → ℝ} {j : Fin n} (hj : j ∈ C) :
    lifted_cover_inequality_coeff C α j = 1 := by
  simp [lifted_cover_inequality_coeff, hj]

/-- Off the cover `C`, the lifted cover coefficient equals the lifting coefficient `α j`. -/
@[simp] theorem lifted_cover_inequality_coeff_of_not_mem
    {C : Finset (Fin n)} {α : Fin n → ℝ} {j : Fin n} (hj : j ∉ C) :
    lifted_cover_inequality_coeff C α j = α j := by
  simp [lifted_cover_inequality_coeff, hj]

/-- The equality section of the `0,1` knapsack polytope at level `|C| - 1` for the lifted
cover coefficients determined by `C` and the values of `α` on its complement. -/
def lifted_cover_face
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) (α : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  face_set
    (zero_one_knapsack_polytope a b)
    (lifted_cover_inequality_coeff C α)
    (cover_inequality_rhs C)

/-- The dot product with the lifted cover coefficient vector splits into the sum of `x` on
the cover `C` and the sum of `α j * x j` on its complement. -/
theorem lifted_cover_inequality_coeff_dotProduct
    (C : Finset (Fin n)) (α x : Fin n → ℝ) :
    lifted_cover_inequality_coeff C α ⬝ᵥ x =
      Finset.sum C x + Finset.sum (Finset.univ \ C) (fun j ↦ α j * x j) := by
  classical
  -- Expand the dot product into the universal sum of coordinate contributions.
  rw [dotProduct]
  calc
    ∑ j, lifted_cover_inequality_coeff C α j * x j
      = ∑ j, if j ∈ C then x j else α j * x j := by
          -- Rewrite each summand using the piecewise description of the coefficient vector.
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hjC : j ∈ C
          · simp [lifted_cover_inequality_coeff, hjC]
          · simp [lifted_cover_inequality_coeff, hjC]
    _ =
        Finset.sum (Finset.univ.filter (fun j ↦ j ∈ C))
            (fun j ↦ if j ∈ C then x j else α j * x j) +
          Finset.sum (Finset.univ.filter (fun j ↦ ¬ j ∈ C))
            (fun j ↦ if j ∈ C then x j else α j * x j) := by
            -- Split the universal sum into the coordinates inside and outside the cover.
            symm
            exact
              Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun j ↦ j ∈ C)
                (fun j ↦ if j ∈ C then x j else α j * x j)
    _ =
        Finset.sum C (fun j ↦ if j ∈ C then x j else α j * x j) +
          Finset.sum (Finset.univ \ C) (fun j ↦ if j ∈ C then x j else α j * x j) := by
            -- Rewrite the filtered pieces as the cover sum and the complementary sum.
            simp [Finset.sdiff_eq_filter]
    _ = Finset.sum C x + Finset.sum (Finset.univ \ C) (fun j ↦ α j * x j) := by
          -- Evaluate the piecewise summands on each side of the partition.
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            simp [hj]
          · apply Finset.sum_congr rfl
            intro j hj
            simp at hj
            simp [hj]

/-- A vector belongs to the lifted cover equality section exactly when it lies in the
`0,1` knapsack polytope and its split lifted cover sum equals `|C| - 1`. -/
theorem mem_lifted_cover_face_iff
    {a : Fin n → ℝ} {b : ℝ} {C : Finset (Fin n)} {α x : Fin n → ℝ} :
    x ∈ lifted_cover_face a b C α ↔
      x ∈ zero_one_knapsack_polytope a b ∧
        Finset.sum C x + Finset.sum (Finset.univ \ C) (fun j ↦ α j * x j) =
          cover_inequality_rhs C := by
  -- Separate polytope membership from the defining hyperplane equation.
  rw [lifted_cover_face, mem_face_set_iff]
  -- Express the hyperplane equation as the sum of the cover and complement contributions.
  rw [lifted_cover_inequality_coeff_dotProduct]

/-- The set of coefficient vectors whose lifted cover equality sections at level `|C| - 1`
are facets of the `0,1` knapsack polytope. Only the values of `α` off `C` enter the lifting. -/
def facet_defining_liftings_of_cover_inequality
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {α : Fin n → ℝ |
    IsFacetOf (zero_one_knapsack_polytope a b) (lifted_cover_face a b C α)}

/-- A coefficient vector belongs to `facet_defining_liftings_of_cover_inequality a b C` exactly
when the corresponding lifted cover face is a facet of the `0,1` knapsack polytope. -/
theorem mem_facet_defining_liftings_of_cover_inequality_iff
    {a : Fin n → ℝ} {b : ℝ} {C : Finset (Fin n)} {α : Fin n → ℝ} :
    α ∈ facet_defining_liftings_of_cover_inequality a b C ↔
      IsFacetOf (zero_one_knapsack_polytope a b) (lifted_cover_face a b C α) :=
  Iff.rfl

end CoverLifting
