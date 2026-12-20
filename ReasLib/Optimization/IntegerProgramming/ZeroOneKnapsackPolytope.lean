/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import ReasLib.Optimization.IntegerProgramming.Knapsack
import Mathlib.Data.Matrix.Mul
import ReasLib.Optimization.IntegerProgramming.ZeroOneCube

/-!
# The binary knapsack polytope

The binary knapsack polytope is the convex hull of the feasible binary vectors.
With nonnegative weights, a coordinate is forced to zero if its item alone
exceeds capacity. When the capacity is also nonnegative, the origin and the
remaining coordinate vectors determine the affine hull. Its dimension is
the number of items whose weights do not exceed capacity. Permuting items
reindexes the feasible set and its hull.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.7.
-/

@[expose] public section

open scoped BigOperators

/-- The `0,1` knapsack polytope is the convex hull of the corresponding `0,1` knapsack set. -/
def zero_one_knapsack_polytope {n : ℕ} (a : Fin n → ℝ) (b : ℝ) : Set (Fin n → ℝ) :=
  convexHull ℝ (zero_one_knapsack_set a b)

/-- The `0,1` knapsack polytope is defined as the convex hull of the corresponding feasible set. -/
theorem zero_one_knapsack_polytope_eq_convexHull {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    zero_one_knapsack_polytope a b = convexHull ℝ (zero_one_knapsack_set a b) := by
  -- This is the defining equation of the polytope.
  rfl

/-- The set of overweight indices consists of those coordinates whose weight exceeds the
capacity. -/
noncomputable def zero_one_knapsack_overweight_indices {n : ℕ} (a : Fin n → ℝ) (b : ℝ) :
    Finset (Fin n) :=
  Finset.univ.filter fun j ↦ b < a j

/-- Every point of the `0,1` knapsack polytope has zero coordinates on the overweight indices. -/
theorem zero_one_knapsack_polytope_subset_zero_on_overweight {n : ℕ}
    (a : Fin n → ℝ) (b : ℝ) (ha : ∀ j, 0 ≤ a j) :
    zero_one_knapsack_polytope a b ⊆
      {x : Fin n → ℝ | ∀ j ∈ zero_one_knapsack_overweight_indices a b, x j = 0} := by
  rw [zero_one_knapsack_polytope_eq_convexHull]
  refine convexHull_min ?_ ?_
  · intro x hx j hj
    rw [mem_zero_one_knapsack_set_iff] at hx
    rcases hx with ⟨hbin, hweight⟩
    have hj_weight : b < a j := by
      simpa [zero_one_knapsack_overweight_indices] using hj
    obtain hxj | hxj := hbin j
    · exact hxj
    · -- If the overweight coordinate were `1`, its weight would already exceed the capacity.
      have hterm_nonneg : ∀ i, 0 ≤ a i * x i := by
        intro i
        obtain hxi | hxi := hbin i
        · simp [hxi]
        · simp [hxi, ha i]
      have hle_sum : a j * x j ≤ ∑ i, a i * x i := by
        exact Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ j)
      rw [hxj, mul_one] at hle_sum
      have hle_b : a j ≤ b := by
        linarith
      exact False.elim <| (not_le.mpr hj_weight) hle_b
  · -- Vanishing of fixed coordinates is preserved under convex combinations.
    intro x hx y hy α β hα hβ hsum j hj
    simp [Pi.add_apply, Pi.smul_apply, hx j hj, hy j hj]

/-- The origin belongs to the `0,1` knapsack polytope whenever the capacity is nonnegative. -/
theorem zero_mem_zero_one_knapsack_polytope {n : ℕ} (a : Fin n → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    (0 : Fin n → ℝ) ∈ zero_one_knapsack_polytope a b := by
  rw [zero_one_knapsack_polytope_eq_convexHull]
  -- The origin is itself a feasible binary point.
  apply subset_convexHull ℝ (zero_one_knapsack_set a b)
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · intro i
    left
    simp
  · simpa using hb

/-- If the weight of coordinate `j` does not exceed the capacity, then the `j`th unit vector
belongs to the `0,1` knapsack polytope. -/
theorem single_one_mem_zero_one_knapsack_polytope {n : ℕ} (a : Fin n → ℝ) {b : ℝ} (j : Fin n)
    (hj : j ∉ zero_one_knapsack_overweight_indices a b) :
    Pi.single j (1 : ℝ) ∈ zero_one_knapsack_polytope a b := by
  rw [zero_one_knapsack_polytope_eq_convexHull]
  -- The `j`th unit vector is binary and its weight is exactly `a j`.
  apply subset_convexHull ℝ (zero_one_knapsack_set a b)
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · intro i
    by_cases hij : i = j
    · right
      subst hij
      simp
    · left
      simp [hij]
  · have hj_le : a j ≤ b := by
      refine not_lt.mp ?_
      simpa [zero_one_knapsack_overweight_indices] using hj
    simpa [Pi.single_apply] using hj_le

/-- The knapsack polytope lies in the coordinate subspace supported on the non-overweight indices. -/
lemma zero_one_knapsack_polytope_subset_spanSubset_nonoverweight {n : ℕ}
    (a : Fin n → ℝ) (b : ℝ) (ha : ∀ j, 0 ≤ a j) :
    zero_one_knapsack_polytope a b ⊆
      (Pi.spanSubset ℝ
        (↑(Finset.univ \ zero_one_knapsack_overweight_indices a b) : Set (Fin n)) :
          Set (Fin n → ℝ)) := by
  intro x hx
  change x ∈
    Pi.spanSubset ℝ (↑(Finset.univ \ zero_one_knapsack_overweight_indices a b) : Set (Fin n))
  rw [Pi.mem_spanSubset_iff]
  intro j hj
  -- A coordinate outside the non-overweight support is overweight, so it must vanish on `P`.
  have hj_over : j ∈ zero_one_knapsack_overweight_indices a b := by
    by_contra hj_not
    exact hj (by simp [hj_not])
  exact zero_one_knapsack_polytope_subset_zero_on_overweight a b ha hx j hj_over

/-- The linear span of the knapsack polytope is exactly the supported coordinate submodule on the non-overweight indices. -/
lemma zero_one_knapsack_polytope_span_eq_spanSubset_nonoverweight {n : ℕ}
    (a : Fin n → ℝ) (b : ℝ) (ha : ∀ j, 0 ≤ a j) :
    Submodule.span ℝ (zero_one_knapsack_polytope a b) =
      Pi.spanSubset ℝ (↑(Finset.univ \ zero_one_knapsack_overweight_indices a b) :
        Set (Fin n)) := by
  let K : Set (Fin n) := ↑(Finset.univ \ zero_one_knapsack_overweight_indices a b)
  refine le_antisymm ?_ ?_
  · -- The polytope already lies in the supported-coordinate submodule.
    exact Submodule.span_le.mpr (zero_one_knapsack_polytope_subset_spanSubset_nonoverweight a b ha)
  · -- Each basis vector in a non-overweight direction belongs to the polytope, hence to its span.
    rw [Pi.spanSubset]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, hjK, rfl⟩
    have hj_not_over : j ∉ zero_one_knapsack_overweight_indices a b := by
      simpa [K] using hjK
    have hsingle : Pi.single j (1 : ℝ) ∈ zero_one_knapsack_polytope a b :=
      single_one_mem_zero_one_knapsack_polytope a j hj_not_over
    simpa [Pi.basisFun_apply] using Submodule.subset_span hsingle

/-- Under nonnegative weights and capacity, the affine-span direction of the `0,1` knapsack
polytope has finrank equal to the ambient dimension minus the number of overweight indices. -/
theorem zero_one_knapsack_polytope_finrank_direction_affineSpan {n : ℕ}
    (a : Fin n → ℝ) (b : ℝ) (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b) :
    Module.finrank ℝ (affineSpan ℝ (zero_one_knapsack_polytope a b)).direction =
      n - (zero_one_knapsack_overweight_indices a b).card := by
  let P := zero_one_knapsack_polytope a b
  let J := zero_one_knapsack_overweight_indices a b
  let K : Set (Fin n) := ↑(Finset.univ \ J)
  have h0 : (0 : Fin n → ℝ) ∈ P := by
    simpa [P] using zero_mem_zero_one_knapsack_polytope a hb
  have h_direction : (affineSpan ℝ P).direction = Submodule.span ℝ P := by
    rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ h0]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [vsub_eq_sub]
    · intro hx
      refine ⟨x, hx, ?_⟩
      simp [vsub_eq_sub]
  have h_span : Submodule.span ℝ P = Pi.spanSubset ℝ K := by
    simpa [P, J, K] using zero_one_knapsack_polytope_span_eq_spanSubset_nonoverweight a b ha
  have hcard : (Finset.univ \ J).card = n - J.card := by
    simpa using Finset.card_sdiff_of_subset (Finset.subset_univ J)
  -- The source proof computes the dimension from the supported-coordinate subspace.
  calc
    Module.finrank ℝ (affineSpan ℝ P).direction
        = Module.finrank ℝ (Submodule.span ℝ P) := by
            rw [h_direction]
    _ = Module.finrank ℝ (Pi.spanSubset ℝ K) := by
      rw [h_span]
    _ = Set.ncard K := by
      rw [Pi.dim_spanSubset]
    _ = (Finset.univ \ J).card := by
      simpa [K] using (Set.ncard_coe_finset (Finset.univ \ J))
    _ = n - J.card := hcard
    _ = n - (zero_one_knapsack_overweight_indices a b).card := by
      rfl

namespace ZeroOneKnapsack

variable {n : ℕ}

/-- Reindexing the weights by `e` preserves binary knapsack feasibility when new coordinate
`i` is sent to old coordinate `e i` in the point. -/
theorem mem_set_reindex_iff (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (b : ℝ)
    (x : Fin n → ℝ) :
    x ∈ zero_one_knapsack_set (a ∘ e) b ↔
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm x ∈
        zero_one_knapsack_set a b := by
  rw [mem_zero_one_knapsack_set_iff, mem_zero_one_knapsack_set_iff]
  change ((∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, (a ∘ e) i * x i ≤ b) ↔
    (∀ j, (x ∘ e.symm) j = 0 ∨ (x ∘ e.symm) j = 1) ∧
      ∑ j, a j * (x ∘ e.symm) j ≤ b
  have hsum := dotProduct_comp_equiv_symm a x e
  rw [dotProduct, dotProduct] at hsum
  rw [hsum]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h j
    exact h (e.symm j)
  · intro h i
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using h (e i)

/-- Sending new coordinate `i` to old coordinate `e i` maps the binary feasible set
with weights `a ∘ e` onto the set with weights `a` at the same capacity. -/
theorem image_set_reindex (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (b : ℝ) :
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm ''
        zero_one_knapsack_set (a ∘ e) b = zero_one_knapsack_set a b := by
  let T := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm
  have h : zero_one_knapsack_set (a ∘ e) b = T ⁻¹' zero_one_knapsack_set a b :=
    Set.ext (mem_set_reindex_iff e a b)
  rw [h]
  exact Set.image_preimage_eq _ T.surjective

/-- Sending new coordinate `i` to old coordinate `e i` maps the knapsack polytope
with weights `a ∘ e` onto the polytope with weights `a` at the same capacity. -/
theorem image_polytope_reindex (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (b : ℝ) :
    (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm ''
        zero_one_knapsack_polytope (a ∘ e) b = zero_one_knapsack_polytope a b := by
  let T := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm
  simp only [zero_one_knapsack_polytope_eq_convexHull]
  change T.toLinearMap '' convexHull ℝ (zero_one_knapsack_set (a ∘ e) b) = _
  rw [LinearMap.image_convexHull]
  exact congrArg (convexHull ℝ) (image_set_reindex e a b)

/-- A point belongs to the knapsack polytope with weights `a ∘ e` exactly when its image
under the coordinate map sending `i` to `e i` belongs to the polytope with weights `a`. -/
theorem mem_polytope_reindex_iff (e : Equiv.Perm (Fin n)) (a : Fin n → ℝ) (b : ℝ)
    (x : Fin n → ℝ) :
    x ∈ zero_one_knapsack_polytope (a ∘ e) b ↔
      (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm x ∈
        zero_one_knapsack_polytope a b := by
  let T := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n ↦ ℝ) e.symm).symm
  rw [← image_polytope_reindex e a b]
  change _ ↔ T x ∈ T '' zero_one_knapsack_polytope (a ∘ e) b
  constructor
  · exact Set.mem_image_of_mem T
  · rintro ⟨y, hy, hyx⟩
    rwa [T.injective hyx] at hy

/-- Every `0/1` knapsack vector lies in the ambient unit box. -/
lemma set_subset_unit_box
    (a : Fin n → ℕ) (b : ℕ) :
    zero_one_knapsack_set (fun i ↦ (a i : ℝ)) (b : ℝ) ⊆
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  refine Set.Subset.trans ?_ (ReasLib.Optimization.IntegerProgramming.zero_one_cube_subset_unit_box n)
  intro x hx
  exact ReasLib.Optimization.IntegerProgramming.mem_zero_one_cube_iff.mpr
    ((mem_zero_one_knapsack_set_iff _ _ x).mp hx).1

/-- The knapsack polytope stays inside the ambient unit box. -/
lemma polytope_subset_unit_box
    (a : Fin n → ℕ) (b : ℕ) :
    zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ) ⊆
      Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  rw [zero_one_knapsack_polytope_eq_convexHull]
  apply ReasLib.Optimization.IntegerProgramming.convexHull_subset_unit_box
  intro x hx
  exact ReasLib.Optimization.IntegerProgramming.mem_zero_one_cube_iff.mpr
    ((mem_zero_one_knapsack_set_iff _ _ x).mp hx).1

/-- Every point of the `0,1` knapsack polytope satisfies
`0 ≤ x i ≤ 1` coordinatewise. -/
lemma coord_bounds
    {a : Fin n → ℕ} {b : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ zero_one_knapsack_polytope (fun i ↦ (a i : ℝ)) (b : ℝ))
    (i : Fin n) :
    0 ≤ x i ∧ x i ≤ 1 := by
  have hxBox := polytope_subset_unit_box a b hx
  rw [Set.mem_univ_pi] at hxBox
  exact hxBox i

/-- If each item fits individually, every coordinate lies outside the overweight index set. -/
lemma not_mem_overweight_of_all_le
    (a : Fin n → ℕ) (b : ℕ) (ha_le_b : ∀ j, a j ≤ b)
    (j : Fin n) :
    j ∉ zero_one_knapsack_overweight_indices (fun i ↦ (a i : ℝ)) (b : ℝ) := by
  have hj_le : (a j : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast ha_le_b j
  -- The singleton is allowed exactly when its weight does not exceed the capacity.
  simpa [zero_one_knapsack_overweight_indices] using
    (show ¬ ((b : ℝ) < (a j : ℝ)) from not_lt.mpr hj_le)

/-- If items `i` and `j` fit together, then the vector with ones in
exactly those two coordinates belongs to the knapsack polytope. -/
lemma add_single_mem_polytope
    (a : Fin n → ℕ) (b : ℕ) {i j : Fin n} (hij : i ≠ j)
    (hpair : a i + a j ≤ b) :
    Pi.single i (1 : ℝ) + Pi.single j 1 ∈
      zero_one_knapsack_polytope (fun k ↦ (a k : ℝ)) (b : ℝ) := by
  rw [zero_one_knapsack_polytope_eq_convexHull]
  -- The two-singleton vector is itself a feasible binary point.
  apply subset_convexHull ℝ (zero_one_knapsack_set (fun k ↦ (a k : ℝ)) (b : ℝ))
  rw [mem_zero_one_knapsack_set_iff]
  constructor
  · intro k
    by_cases hki : k = i
    · right
      subst hki
      simp [hij]
    · by_cases hkj : k = j
      · right
        subst hkj
        simp [hij]
      · left
        simp [hki, hkj]
  · have hpair_real : (a i : ℝ) + (a j : ℝ) ≤ (b : ℝ) := by
      exact_mod_cast hpair
    -- The weight sum splits across the two singleton supports.
    have hweight :
        (fun k ↦ (a k : ℝ)) ⬝ᵥ (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ≤ (b : ℝ) := by
      rw [dotProduct_add, dotProduct_single_one, dotProduct_single_one]
      exact hpair_real
    simpa [dotProduct] using hweight

end ZeroOneKnapsack
