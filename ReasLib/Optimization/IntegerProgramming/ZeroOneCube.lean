/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.SetNotationForOrder
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Strict.Extreme
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.InformationTheory.Hamming
public import ReasLib.Optimization.IntegerProgramming.ZeroOne
public import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Binary vertices of the unit cube

The binary vectors are exactly the extreme points of the real unit box, and
every subset of binary vectors is the extreme-point set of its convex hull.
For two binary vertices, the sum of the absolute coordinate differences
counts the coordinates in which they disagree. In particular, cube adjacency
corresponds to distance one.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.18.
-/

open scoped BigOperators

@[expose] public section
namespace ReasLib.Optimization.IntegerProgramming

/-- The `0,1` cube in `ℝ^n`, represented as the product set with each coordinate in `{0, 1}`. -/
def zero_one_cube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi fun _ : Fin n ↦ ({0, 1} : Set ℝ)

/-- Membership in the `0,1` cube is equivalent to the coordinatewise `0/1` condition. -/
theorem mem_zero_one_cube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ zero_one_cube n ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  simp [zero_one_cube]

/-- On a `0,1` vector, the dot product is the sum over the coordinates
equal to `1`. -/
lemma dotProduct_eq_sum_one_coordinates
    {n : ℕ} (c : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ zero_one_cube n) :
    c ⬝ᵥ x = Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
  classical
  -- Replace each coordinate contribution by `c i` or `0` according to whether `x i = 1`.
  calc
    c ⬝ᵥ x = ∑ i, if x i = 1 then c i else 0 := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases (mem_zero_one_cube_iff.mp hx) i with hxi | hxi
      · simp [hxi]
      · simp [hxi]
    _ = Finset.sum (Finset.univ.filter (fun i : Fin n ↦ x i = 1)) c := by
      rw [Finset.sum_filter]

/-- The `0,1` cube is contained in the product of unit intervals. -/
lemma zero_one_cube_subset_unit_box (n : ℕ) :
    zero_one_cube n ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  intro x hx
  rw [mem_zero_one_cube_iff] at hx
  rw [Set.mem_univ_pi]
  intro i
  rcases hx i with h0 | h1
  · rw [h0]
    simp
  · rw [h1]
    simp

/-- The extreme points of the product of unit intervals are exactly the `0,1` cube. -/
lemma extremePoints_unit_box_eq_zero_one_cube (n : ℕ) :
    (Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ = zero_one_cube n := by
  rw [extremePoints_pi]
  ext x
  simp [zero_one_cube, Set.extremePoints_Icc, zero_le_one]

/-- The convex hull of a subset of the `0,1` cube is contained in the product of unit intervals. -/
lemma convexHull_subset_unit_box {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : S ⊆ zero_one_cube n) :
    convexHull ℝ S ⊆ Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1) := by
  refine convexHull_min (hS.trans (zero_one_cube_subset_unit_box n)) ?_
  exact convex_pi (fun _ _ => convex_Icc (0 : ℝ) 1)

/-- Every point of a subset of the `0,1` cube is an extreme point of its convex hull. -/
lemma mem_extremePoints_convexHull_of_mem_zero_one_set
    {n : ℕ} {S : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hS : S ⊆ zero_one_cube n) (hx : x ∈ S) :
    x ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hxHull : x ∈ convexHull ℝ S := subset_convexHull ℝ S hx
  have hxBoxExtreme :
      x ∈ (Set.univ.pi (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)).extremePoints ℝ := by
    rw [extremePoints_unit_box_eq_zero_one_cube]
    exact hS hx
  apply inter_extremePoints_subset_extremePoints_of_subset (convexHull_subset_unit_box hS)
  exact ⟨hxHull, hxBoxExtreme⟩

/-- A subset of the `0,1` cube is exactly the set of extreme points of its convex hull. -/
theorem zero_one_set_eq_extremePoints_convexHull
    {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : S ⊆ zero_one_cube n) :
    S = (convexHull ℝ S).extremePoints ℝ := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    exact mem_extremePoints_convexHull_of_mem_zero_one_set hS hx
  · exact extremePoints_convexHull_subset

/-- The support of a `0,1`-vertex of the hypercube: the coordinates where the vertex is equal to
`1`. -/
noncomputable def hypercubeVertexSupport {n : ℕ} (v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ v j = 1

/-- Two hypercube vertices are adjacent when they differ in exactly one coordinate. -/
def HypercubeAdjacent {n : ℕ} (u v : Fin n → ℝ) : Prop :=
  is_zero_one_vector u ∧ is_zero_one_vector v ∧
    hammingDist u v = 1

/-- A hypercube vertex lies in the unit cube. -/
lemma is_zero_one_vector.mem_unit_cube {n : ℕ} {v : Fin n → ℝ}
    (hv : is_zero_one_vector v) :
    v ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  refine ⟨fun i ↦ is_zero_one_vector.nonneg hv i, ?_⟩
  intro i
  rcases is_zero_one_vector.apply hv i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Distinct hypercube vertices differ in at least one coordinate, so
their `ℓ¹` distance is at least `1`. -/
lemma one_le_l1_distance_of_ne_hypercube_vertices {n : ℕ} {v w : Fin n → ℝ}
    (hv : is_zero_one_vector v) (hw : is_zero_one_vector w) (hvw : w ≠ v) :
    1 ≤ ∑ j : Fin n, |w j - v j| := by
  classical
  -- Pick a coordinate where the two binary vectors differ.
  have hcoord : ∃ i : Fin n, w i ≠ v i := by
    by_contra hcoord
    apply hvw
    ext i
    by_contra hneq
    exact hcoord ⟨i, hneq⟩
  rcases hcoord with ⟨i, hi⟩
  have hi_abs : |w i - v i| = 1 := by
    rcases is_zero_one_vector.apply hw i with hwi0 | hwi1 <;> rcases is_zero_one_vector.apply hv i with hvi0 | hvi1
    · exfalso
      apply hi
      simp [hwi0, hvi0]
    · simp [hwi0, hvi1]
    · simp [hwi1, hvi0]
    · exfalso
      apply hi
      simp [hwi1, hvi1]
  have hi_mem_univ : i ∈ Finset.univ := Finset.mem_univ i
  have hi_le_sum : |w i - v i| ≤ Finset.univ.sum (fun j : Fin n ↦ |w j - v j|) := by
    simpa using
      (Finset.single_le_sum
        (fun j _ ↦ abs_nonneg (w j - v j))
        hi_mem_univ :
          |w i - v i| ≤ Finset.univ.sum (fun j : Fin n ↦ |w j - v j|))
  -- Compare the full sum with the nonzero coordinate contribution.
  have hi_one : (1 : ℝ) ≤ |w i - v i| := by
    simp [hi_abs]
  exact hi_one.trans hi_le_sum

/-- If a nonbinary point `x` has `ℓ¹` distance one from a binary vertex `v`, then `v` agrees
with `x` at every coordinate where `x` is zero or one. -/
lemma eq_on_binary_coordinates_of_l1_eq_one
    {n : ℕ} {v x : Fin n → ℝ}
    (hv : is_zero_one_vector v)
    (hactive : ∑ j : Fin n, |x j - v j| = 1)
    (hfrac : ¬ is_zero_one_vector x) :
    ∀ i : Fin n, (x i = 0 ∨ x i = 1) → v i = x i := by
  classical
  -- Pick a genuinely fractional coordinate of `x`; it contributes positive `ℓ¹` distance to any
  -- binary vertex, so an integral mismatch would force the active sum strictly above `1`.
  have hfrac_coord : ∃ k : Fin n, x k ≠ 0 ∧ x k ≠ 1 := by
    by_contra hno
    apply hfrac
    apply is_zero_one_vector_iff.mpr
    intro i
    by_contra hxi
    have hxi' : x i ≠ 0 ∧ x i ≠ 1 := by
      simpa [not_or] using hxi
    exact hno ⟨i, hxi'⟩
  rcases hfrac_coord with ⟨k, hk0, hk1⟩
  intro i hxi
  by_contra hvi
  have hki : k ≠ i := by
    intro hEq
    subst hEq
    rcases hxi with hxi0 | hxi1
    · exact hk0 hxi0
    · exact hk1 hxi1
  have hk_pos : 0 < |x k - v k| := by
    rcases is_zero_one_vector.apply hv k with hvk0 | hvk1
    · rw [hvk0, sub_zero]
      exact abs_pos.mpr hk0
    · have : x k - 1 ≠ 0 := sub_ne_zero.mpr hk1
      simpa [hvk1] using abs_pos.mpr this
  have hi_abs : |x i - v i| = 1 := by
    rcases hxi with hxi0 | hxi1 <;> rcases is_zero_one_vector.apply hv i with hvi0 | hvi1
    · exfalso
      apply hvi
      simp [hxi0, hvi0]
    · simp [hxi0, hvi1]
    · simp [hxi1, hvi0]
    · exfalso
      apply hvi
      simp [hxi1, hvi1]
  have hk_le :
      |x k - v k| ≤ (Finset.univ.erase i).sum (fun j : Fin n ↦ |x j - v j|) := by
    have hk_mem : k ∈ Finset.univ.erase i := by
      simp [hki]
    exact Finset.single_le_sum
      (fun j _ ↦ abs_nonneg (x j - v j))
      hk_mem
  have hsum_gt :
      1 < ∑ j : Fin n, |x j - v j| := by
    calc
      1 = |x i - v i| := hi_abs.symm
      _ < |x i - v i| + (Finset.univ.erase i).sum (fun j : Fin n ↦ |x j - v j|) := by
        have : 0 < (Finset.univ.erase i).sum (fun j : Fin n ↦ |x j - v j|) :=
          lt_of_lt_of_le hk_pos hk_le
        linarith
      _ = ∑ j : Fin n, |x j - v j| := by
        rw [add_comm]
        exact Finset.sum_erase_add
          (s := Finset.univ)
          (a := i)
          (f := fun j : Fin n ↦ |x j - v j|)
          (Finset.mem_univ i)
  rw [hactive] at hsum_gt
  linarith

/-- The `0/1` vertices of the `n`-hypercube form a finite set. -/
lemma finite_zero_one_vectors (n : ℕ) :
    ({v : Fin n → ℝ | is_zero_one_vector v} : Set (Fin n → ℝ)).Finite := by
  simpa only [is_zero_one_vector_iff, Set.mem_insert_iff, Set.mem_singleton_iff] using
    (Set.Finite.pi' (t := fun _ : Fin n ↦ ({0, 1} : Set ℝ))
      (fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0))

/-- The `ℓ¹` distance
between two binary vertices counts their differing coordinates. -/
lemma l1Distance_eq_disagreementCard {n : ℕ} {v w : Fin n → ℝ}
    (hv : is_zero_one_vector v) (hw : is_zero_one_vector w) :
    ∑ i : Fin n, |v i - w i| =
      ((Finset.univ.filter fun i ↦ v i ≠ w i).card : ℝ) := by
  classical
  -- Each binary coordinate contributes either zero or one.
  calc
    ∑ i : Fin n, |v i - w i| =
        ∑ i : Fin n, if v i ≠ w i then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rcases is_zero_one_vector.apply hv i with hvi | hvi <;> rcases is_zero_one_vector.apply hw i with hwi | hwi <;>
        simp [hvi, hwi]
    _ = ((Finset.univ.filter fun i ↦ v i ≠ w i).card : ℝ) := by
      simpa using
        (Finset.sum_boole (R := ℝ) (fun i : Fin n ↦ v i ≠ w i) Finset.univ)

end ReasLib.Optimization.IntegerProgramming
