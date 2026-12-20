/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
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

namespace KnapsackCoverLifting

/-- The coefficient vector for natural lifting indices `h` has value `1` on `C` and the real
cast of `h j` at each index `j` off the cover. -/
abbrev natCoeff
    (C : Finset (Fin n))
    (h : Fin n → ℕ) : Fin n → ℝ :=
  lifted_cover_inequality_coeff C fun j ↦ (h j : ℝ)

/-- At each index, the lifted coefficient is `1` on the cover and the cast of its natural
lifting index off the cover. -/
theorem natCoeff_apply
    (C : Finset (Fin n))
    (h : Fin n → ℕ)
    (j : Fin n) :
    natCoeff C h j = if j ∈ C then 1 else (h j : ℝ) := by
  exact lifted_cover_inequality_coeff_apply C (fun k ↦ (h k : ℝ)) j

/-- The lifted coefficient is `1` at every index on the cover. -/
@[simp] theorem natCoeff_of_mem
    {C : Finset (Fin n)}
    {h : Fin n → ℕ}
    {j : Fin n}
    (hj : j ∈ C) :
    natCoeff C h j = 1 :=
  lifted_cover_inequality_coeff_of_mem (α := fun k ↦ (h k : ℝ)) hj

/-- The lifted coefficient is the cast of `h j` at an index `j` off the cover. -/
@[simp] theorem natCoeff_of_not_mem
    {C : Finset (Fin n)}
    {h : Fin n → ℕ}
    {j : Fin n}
    (hj : j ∉ C) :
    natCoeff C h j = (h j : ℝ) :=
  lifted_cover_inequality_coeff_of_not_mem (α := fun k ↦ (h k : ℝ)) hj

/-- The lifted dot product is the sum of the coordinates on `C` plus the sum of
`h(j) x_j` off the cover. -/
theorem natCoeff_dotProduct
    (C : Finset (Fin n))
    (h : Fin n → ℕ)
    (x : Fin n → ℝ) :
    natCoeff C h ⬝ᵥ x =
      Finset.sum C (fun j ↦ x j) +
        Finset.sum (Finset.univ \ C) (fun j ↦ (h j : ℝ) * x j) := by
  -- This is exactly the generic lifted-cover dot-product identity specialized to `α j = h j`.
  simpa [natCoeff] using
    lifted_cover_inequality_coeff_dotProduct C (fun j ↦ (h j : ℝ)) x

end KnapsackCoverLifting

/-- The valid liftings of the minimal cover inequality attached to `C` are the coefficient
vectors that keep coefficient `1` on `C` and yield a valid inequality for the `0,1` knapsack
polytope. -/
def valid_liftings_of_minimal_cover_inequality
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {α |
    (∀ j ∈ C, α j = 1) ∧
      is_valid_inequality
        (zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
        α
        (cover_inequality_rhs C)}

/-- Membership in `valid_liftings_of_minimal_cover_inequality weights capacity C` means keeping
the cover coefficients equal to `1` and being valid for the knapsack polytope. -/
theorem mem_valid_liftings_of_minimal_cover_inequality_iff
    {weights : Fin n → ℕ}
    {capacity : ℕ}
    {C : Finset (Fin n)}
    {α : Fin n → ℝ} :
    α ∈ valid_liftings_of_minimal_cover_inequality weights capacity C ↔
      (∀ j ∈ C, α j = 1) ∧
        is_valid_inequality
          (zero_one_knapsack_polytope (fun j ↦ (weights j : ℝ)) (capacity : ℝ))
          α
          (cover_inequality_rhs C) :=
  Iff.rfl

/-- The facet-defining liftings are the valid liftings of the minimal cover inequality whose
lifted equality face is a facet of the binary knapsack polytope. -/
def facet_defining_liftings_of_minimal_cover_inequality
    (weights : Fin n → ℕ)
    (capacity : ℕ)
    (C : Finset (Fin n)) :
    Set (Fin n → ℝ) :=
  {α |
    α ∈ valid_liftings_of_minimal_cover_inequality weights capacity C ∧
      α ∈ facet_defining_liftings_of_cover_inequality
        (fun j ↦ (weights j : ℝ))
        (capacity : ℝ)
        C}

/-- Membership in the facet-defining lifting set requires both valid lifting membership and the
lifted cover facet condition. -/
theorem mem_facet_defining_liftings_of_minimal_cover_inequality_iff
    {weights : Fin n → ℕ}
    {capacity : ℕ}
    {C : Finset (Fin n)}
    {α : Fin n → ℝ} :
    α ∈ facet_defining_liftings_of_minimal_cover_inequality weights capacity C ↔
      α ∈ valid_liftings_of_minimal_cover_inequality weights capacity C ∧
        α ∈ facet_defining_liftings_of_cover_inequality
          (fun j ↦ (weights j : ℝ))
          (capacity : ℝ)
          C :=
  Iff.rfl

namespace KnapsackCoverLifting

private theorem coverRhs_reindex (e : Equiv.Perm (Fin n)) {C C' : Finset (Fin n)}
    (hC : ∀ i, e i ∈ C ↔ i ∈ C') :
    cover_inequality_rhs C' = cover_inequality_rhs C := by
  have hmap : C' = C.map e.symm.toEmbedding := by
    ext i
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
    exact (hC i).symm
  rw [cover_inequality_rhs_eq, cover_inequality_rhs_eq, hmap, Finset.card_map]

/-- If `e` sends membership in `C'` to membership in `C`, the lifted coefficient vector
for `C'` and `α ∘ e` is the reindexing of the lifted coefficient vector for `C` and `α`. -/
theorem coeff_reindex (e : Equiv.Perm (Fin n)) {C C' : Finset (Fin n)}
    (hC : ∀ i, e i ∈ C ↔ i ∈ C') (α : Fin n → ℝ) :
    lifted_cover_inequality_coeff C' (α ∘ e) = lifted_cover_inequality_coeff C α ∘ e := by
  funext i
  simp only [Function.comp_apply, lifted_cover_inequality_coeff_apply, hC i]

/-- A point is in the reindexed lifted cover equality face exactly when its image is in
the original face, provided `e i ∈ C ↔ i ∈ C'` for each index `i`. -/
theorem mem_face_reindex_iff (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (b : ℝ)
    {C C' : Finset (Fin n)} (hC : ∀ i, e i ∈ C ↔ i ∈ C') (α x : Fin n → ℝ) :
    x ∈ lifted_cover_face (a ∘ e) b C' (α ∘ e) ↔
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm x ∈
        lifted_cover_face a b C α := by
  rw [lifted_cover_face, lifted_cover_face, mem_face_set_iff, mem_face_set_iff,
    coeff_reindex e hC, coverRhs_reindex e hC, ZeroOneKnapsack.mem_polytope_reindex_iff e]
  have hdot :
      (lifted_cover_inequality_coeff C α ∘ e) ⬝ᵥ x =
        lifted_cover_inequality_coeff C α ⬝ᵥ
          (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm x :=
    (dotProduct_comp_equiv_symm (lifted_cover_inequality_coeff C α) x e).symm
  rw [hdot]

/-- The map sending new coordinate `i` to old coordinate `e i` carries the reindexed
lifted cover equality face onto the original face when `C'` corresponds to `C` under `e`. -/
theorem image_face_reindex (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (b : ℝ)
    {C C' : Finset (Fin n)} (hC : ∀ i, e i ∈ C ↔ i ∈ C') (α : Fin n → ℝ) :
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm ''
        lifted_cover_face (a ∘ e) b C' (α ∘ e) = lifted_cover_face a b C α := by
  let T := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm
  have h : lifted_cover_face (a ∘ e) b C' (α ∘ e) = T ⁻¹' lifted_cover_face a b C α :=
    Set.ext (mem_face_reindex_iff e a b hC α)
  rw [h]
  exact Set.image_preimage_eq _ T.surjective

/-- For corresponding covers, reindexing preserves and reflects both fixed unit coefficients
on the cover and validity of the lifted inequality on the knapsack polytope. -/
theorem mem_validLiftings_reindex_iff (e : Equiv.Perm (Fin n)) (a : Fin n → ℕ) (b : ℕ)
    {C C' : Finset (Fin n)} (hC : ∀ i, e i ∈ C ↔ i ∈ C') (α : Fin n → ℝ) :
    α ∈ valid_liftings_of_minimal_cover_inequality a b C ↔
      α ∘ e ∈ valid_liftings_of_minimal_cover_inequality (a ∘ e) b C' := by
  let T := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm
  have hdot (x : Fin n → ℝ) : (α ∘ e) ⬝ᵥ x = α ⬝ᵥ T x :=
    (dotProduct_comp_equiv_symm α x e).symm
  rw [mem_valid_liftings_of_minimal_cover_inequality_iff,
    mem_valid_liftings_of_minimal_cover_inequality_iff, coverRhs_reindex e hC]
  refine and_congr ?_ ?_
  · constructor
    · intro h i hi
      exact h (e i) ((hC i).mpr hi)
    · intro h j hj
      have hi : e (e.symm j) ∈ C := by simpa only [Equiv.apply_symm_apply] using hj
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
        h (e.symm j) ((hC _).mp hi)
  · rw [is_valid_inequality_iff, is_valid_inequality_iff]
    have hmem := ZeroOneKnapsack.mem_polytope_reindex_iff e (fun i ↦ (a i : ℝ)) (b : ℝ)
    constructor
    · intro h x hx
      rw [hdot]
      exact h ((hmem x).mp hx)
    · intro h y hy
      have hx := (hmem (T.symm y)).mpr (by
        change T (T.symm y) ∈ _
        rw [T.apply_symm_apply]
        exact hy)
      have hle := h hx
      rw [hdot, T.apply_symm_apply] at hle
      exact hle

/-- For corresponding covers, the lifted equality face is a facet of the original
knapsack polytope exactly when the reindexed equality face is a facet of the reindexed polytope. -/
theorem mem_coverFacetLiftings_reindex_iff (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (b : ℝ)
    {C C' : Finset (Fin n)} (hC : ∀ i, e i ∈ C ↔ i ∈ C') (α : Fin n → ℝ) :
    α ∈ facet_defining_liftings_of_cover_inequality a b C ↔
      α ∘ e ∈ facet_defining_liftings_of_cover_inequality (a ∘ e) b C' := by
  rw [mem_facet_defining_liftings_of_cover_inequality_iff,
    mem_facet_defining_liftings_of_cover_inequality_iff]
  have h := isFacetOf_image_continuousLinearEquiv
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm
    (A := zero_one_knapsack_polytope (a ∘ e) b)
    (B := lifted_cover_face (a ∘ e) b C' (α ∘ e))
  rw [ZeroOneKnapsack.image_polytope_reindex, image_face_reindex e a b hC α] at h
  exact h.symm

/-- For corresponding covers, reindexing preserves and reflects membership in the set
of liftings that are both valid and facet-defining. -/
theorem mem_facetDefiningLiftings_reindex_iff (e : Equiv.Perm (Fin n))
    (a : Fin n → ℕ) (b : ℕ) {C C' : Finset (Fin n)} (hC : ∀ i, e i ∈ C ↔ i ∈ C')
    (α : Fin n → ℝ) :
    α ∈ facet_defining_liftings_of_minimal_cover_inequality a b C ↔
      α ∘ e ∈ facet_defining_liftings_of_minimal_cover_inequality (a ∘ e) b C' := by
  rw [mem_facet_defining_liftings_of_minimal_cover_inequality_iff,
    mem_facet_defining_liftings_of_minimal_cover_inequality_iff]
  exact and_congr (mem_validLiftings_reindex_iff e a b hC α)
    (mem_coverFacetLiftings_reindex_iff e (fun i ↦ (a i : ℝ)) (b : ℝ) hC α)

end KnapsackCoverLifting

end CoverLifting
