/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Tactic.Convert
public import ReasLib.Analysis.Convex.FiniteCombination
public import ReasLib.Analysis.Convex.FinitelyGeneratedCone
public import ReasLib.Optimization.LinearProgramming

/-!
# Homogenizing matrix polyhedra

Adding a height coordinate gives the homogeneous inequalities `Ax ≤ τ • b` and
`0 ≤ τ`. The height-one slice recovers the original feasible region, and the
real construction commutes with casting the rational matrix to real coefficients.
For a vertex–ray presentation, the lifted vertex columns have height one and
the lifted ray columns height zero. The height-one slice of their conic hull
is the sum of the vertex convex hull and the ray cone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 3.12, 3.13, and 4.8.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

/-- The homogeneous matrix whose non-last rows are
`(A_i, -b_i)` and whose last row is `(0, -1)`. -/
def homogenized_polyhedron_matrix
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  fun i ↦
    Fin.lastCases
      (Fin.snoc (fun _ : Fin n ↦ (0 : ℝ)) (-1))
      (fun i' ↦ Fin.snoc (A i') (-b i'))
      i

/-- The rational homogenized inequality matrix has rows `(Aᵢ, -bᵢ)` and final row `(0, -1)`. -/
def Matrix.ratHomogenizedPolyhedronMatrix
    {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) :
    Matrix (Fin (m + 1)) (Fin (k + 1)) ℚ :=
  fun i ↦
    Fin.lastCases
      (Fin.snoc (fun _ : Fin k ↦ (0 : ℚ)) (-1))
      (fun i' ↦ Fin.snoc (A i') (-b i'))
      i

/-- Casting the rational homogenized matrix to `ℝ` gives the real homogenized matrix
of the entrywise casts of `A` and `b`. -/
lemma Matrix.ratHomogenizedPolyhedronMatrix_map
    {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ) :
    (Matrix.ratHomogenizedPolyhedronMatrix A b).map (Rat.castHom ℝ) =
      homogenized_polyhedron_matrix (A.map (Rat.castHom ℝ)) (fun i ↦ (b i : ℝ)) := by
  -- Compare the final row and the original inequality rows coordinatewise.
  ext i j
  cases i using Fin.lastCases with
  | last =>
      cases j using Fin.lastCases with
      | last =>
          simp [Matrix.ratHomogenizedPolyhedronMatrix, homogenized_polyhedron_matrix]
      | cast j =>
          simp [Matrix.ratHomogenizedPolyhedronMatrix, homogenized_polyhedron_matrix]
  | cast i =>
      cases j using Fin.lastCases with
      | last =>
          simp [Matrix.ratHomogenizedPolyhedronMatrix, homogenized_polyhedron_matrix]
      | cast j =>
          simp [Matrix.ratHomogenizedPolyhedronMatrix, homogenized_polyhedron_matrix]

/-- Multiplying the homogenized matrix by `(x,y)` produces the
rowwise slacks `A *ᵥ x - y • b` together with the final coordinate `-y`. -/
lemma homogenized_polyhedron_matrix_mulVec_snoc
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (y : ℝ) :
    homogenized_polyhedron_matrix A b *ᵥ Fin.snoc x y =
      Fin.snoc (fun i ↦ (A *ᵥ x) i - y * b i) (-y) := by
  -- Evaluate the homogenized system row by row.
  ext i
  cases i using Fin.lastCases with
  | last =>
      -- The final row is exactly the constraint `-y ≤ 0`.
      simp [homogenized_polyhedron_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  | cast i =>
      -- Each original row becomes `(A_i, -b_i) · (x, y) = (A *ᵥ x)_i - y b_i`.
      simp [homogenized_polyhedron_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
        sub_eq_add_neg, mul_comm]

/-- At height `y`, the homogenized inequalities hold exactly when
`A *ᵥ x ≤ fun i ↦ y * b i` and `0 ≤ y`. -/
lemma mem_homogenized_polyhedron_cone_iff_general
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (y : ℝ) :
    Fin.snoc x y ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 ↔
      (A *ᵥ x ≤ fun i ↦ y * b i) ∧ 0 ≤ y := by
  -- Expand the homogenized inequalities and separate the visible and final coordinates.
  change homogenized_polyhedron_matrix A b *ᵥ Fin.snoc x y ≤ 0 ↔
    (A *ᵥ x ≤ fun i ↦ y * b i) ∧ 0 ≤ y
  rw [homogenized_polyhedron_matrix_mulVec_snoc]
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro i
      have hi := hx i.castSucc
      exact sub_nonpos.mp (by simpa using hi)
    · have hlast := hx (Fin.last m)
      exact neg_nonpos.mp (by simpa using hlast)
  · rintro ⟨hx, hy⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simpa using neg_nonpos.mpr hy
    · have hi := hx i
      simpa using sub_nonpos.mpr hi

/-- The `y = 1` slice of the homogenized cone is the original
polyhedron. -/
lemma mem_homogenized_polyhedron_cone_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin.snoc x 1 ∈ primal_feasible_region (homogenized_polyhedron_matrix A b) 0 ↔
      x ∈ primal_feasible_region A b := by
  -- Rewrite the homogeneous inequalities and read off the non-last coordinates.
  rw [mem_primal_feasible_region_iff A b x]
  simpa using
    (mem_homogenized_polyhedron_cone_iff_general A b x (1 : ℝ))

/-- The lifted matrix whose first columns are `(v,1)` and whose
remaining columns are `(r,0)`. -/
def lifted_vertex_ray_matrix
    {n p q : ℕ} (v : Fin p → Fin n → ℝ) (rays : Fin q → Fin n → ℝ) :
    Matrix (Fin (n + 1)) (Fin (p + q)) ℝ :=
  let V : Matrix (Fin (n + 1)) (Fin p) ℝ :=
    fun i j ↦ Fin.lastCases (1 : ℝ) (fun i' ↦ v j i') i
  let R : Matrix (Fin (n + 1)) (Fin q) ℝ :=
    fun i j ↦ Fin.lastCases (0 : ℝ) (fun i' ↦ rays j i') i
  (Matrix.fromCols V R).submatrix (Equiv.refl _) finSumFinEquiv.symm

/-- Multiplying the lifted vertex/ray matrix by appended coefficients
recovers the visible-space linear combination and stores the vertex-weight sum in the last
coordinate. -/
lemma lifted_vertex_ray_matrix_mulVec_append
    {n p q : ℕ} (v : Fin p → Fin n → ℝ) (rays : Fin q → Fin n → ℝ)
    (lam : Fin p → ℝ) (mu : Fin q → ℝ) :
    lifted_vertex_ray_matrix v rays *ᵥ Fin.append lam mu =
      Fin.snoc (∑ j, lam j • v j + ∑ j, mu j • rays j) (∑ j, lam j) := by
  -- Reindex the column split back to the block matrix and use `fromCols_mulVec`.
  let V : Matrix (Fin (n + 1)) (Fin p) ℝ :=
    fun i j ↦ Fin.lastCases (1 : ℝ) (fun i' ↦ v j i') i
  let R : Matrix (Fin (n + 1)) (Fin q) ℝ :=
    fun i j ↦ Fin.lastCases (0 : ℝ) (fun i' ↦ rays j i') i
  have happend : Fin.append lam mu ∘ finSumFinEquiv = Sum.elim lam mu := by
    funext j
    cases j <;> simp
  have hmul :=
    Matrix.submatrix_mulVec_equiv (Matrix.fromCols V R) (Fin.append lam mu)
      (Equiv.refl _) finSumFinEquiv.symm
  calc
    lifted_vertex_ray_matrix v rays *ᵥ Fin.append lam mu
        = Matrix.fromCols V R *ᵥ Sum.elim lam mu := by
          ext i
          have hi := congrFun hmul i
          simpa [lifted_vertex_ray_matrix, V, R, happend] using hi
    _ = V *ᵥ lam + R *ᵥ mu := by
          exact Matrix.fromCols_mulVec_sumElim V R lam mu
    _ = Fin.snoc (∑ j, lam j • v j + ∑ j, mu j • rays j) (∑ j, lam j) := by
          ext i
          cases i using Fin.lastCases with
          | last =>
              simp [V, R, Matrix.mulVec, dotProduct]
          | cast i =>
              simp [V, R, Matrix.mulVec, dotProduct, mul_comm]

/-- The `y = 1` slice of a homogeneous system `M *ᵥ z ≤ 0` is the
ordinary polyhedron with coefficient matrix given by the non-last columns and right-hand side
`-M_last`. -/
lemma slice_one_homogeneous_polyhedron_eq_polyhedron
    {m n : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℝ) :
    {x : Fin n → ℝ | Fin.snoc x 1 ∈ primal_feasible_region M 0} =
      primal_feasible_region (fun i j ↦ M i j.castSucc) (fun i ↦ -M i (Fin.last n)) := by
  ext x
  -- Expand the homogeneous inequalities and isolate the trailing coefficient.
  change M *ᵥ Fin.snoc x 1 ≤ 0 ↔
    (fun i ↦ ∑ j : Fin n, M i j.castSucc * x j) ≤ fun i ↦ -M i (Fin.last n)
  constructor
  · intro hx i
    have hi := hx i
    have hi' :
        M i (Fin.last n) + ∑ x_1 : Fin n, x x_1 * M i x_1.castSucc ≤ 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, add_comm, add_left_comm, add_assoc,
        mul_comm] using hi
    have hi'' : M i (Fin.last n) + ∑ j : Fin n, M i j.castSucc * x j ≤ 0 := by
      simpa [mul_comm] using hi'
    linarith [hi'']
  · intro hx i
    have hi' : ∑ j : Fin n, M i j.castSucc * x j ≤ -M i (Fin.last n) := by
      simpa using hx i
    have hi'' : ∑ x_1 : Fin n, x x_1 * M i x_1.castSucc ≤ -M i (Fin.last n) := by
      simpa [mul_comm] using hi'
    have : M i (Fin.last n) + ∑ x_1 : Fin n, x x_1 * M i x_1.castSucc ≤ 0 := by
      linarith [hi'']
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, add_comm, add_left_comm, add_assoc,
      mul_comm] using this

/-- When every generator of `matrix_cone R` has nonnegative last
coordinate, the `y = 1` slice is the Minkowski sum of the convex hull of the normalized
positive-height generators and the cone of the zero-height generators. -/
lemma mem_columnCone_slice_one_iff
    {n k : ℕ} (R : Matrix (Fin (n + 1)) (Fin k) ℝ)
    (hlast : ∀ j : Fin k, 0 ≤ R (Fin.last n) j)
    {x : Fin n → ℝ} :
    let J₁ : Type := {j : Fin k // 0 < R (Fin.last n) j}
    let J₀ : Type := {j : Fin k // R (Fin.last n) j = 0}
    let v : J₁ → Fin n → ℝ := fun a i ↦ R i.castSucc a.1 / R (Fin.last n) a.1
    let r : J₀ → Fin n → ℝ := fun b i ↦ R i.castSucc b.1
    Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ ((matrix_cone R :
      PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) ↔
      x ∈ convexHull ℝ (Set.range v) + Conic.cone ℝ (Set.range r) := by
  dsimp
  let J₁ : Type := {j : Fin k // 0 < R (Fin.last n) j}
  let J₀ : Type := {j : Fin k // R (Fin.last n) j = 0}
  let v : J₁ → Fin n → ℝ := fun a i ↦ R i.castSucc a.1 / R (Fin.last n) a.1
  let r : J₀ → Fin n → ℝ := fun b i ↦ R i.castSucc b.1
  constructor
  · intro hx
    rcases mem_matrix_cone_iff.mp hx with ⟨ξ, hξ_nonneg, hξx⟩
    let lam : J₁ → ℝ := fun a ↦ ξ a.1 * R (Fin.last n) a.1
    let μ : J₀ → ℝ := fun b ↦ ξ b.1
    have hlam_nonneg : ∀ a : J₁, 0 ≤ lam a := by
      intro a
      exact mul_nonneg (hξ_nonneg a.1) (hlast a.1)
    have hμ_nonneg : ∀ b : J₀, 0 ≤ μ b := by
      intro b
      exact hξ_nonneg b.1
    have hnot_pos_iff_zero : ∀ j : Fin k, (¬ 0 < R (Fin.last n) j) ↔ R (Fin.last n) j = 0 := by
      intro j
      constructor
      · intro hj
        exact le_antisymm (not_lt.mp hj) (hlast j)
      · intro hj
        simp [hj]
    have hle_iff_zero : ∀ j : Fin k, (R (Fin.last n) j ≤ 0) ↔ R (Fin.last n) j = 0 := by
      intro j
      constructor
      · intro hj
        exact le_antisymm hj (hlast j)
      · intro hj
        simp [hj]
    have hlast_sum :
        (1 : ℝ) = ∑ j : Fin k, ξ j * R (Fin.last n) j := by
      -- The last coordinate of `R *ᵥ ξ` records the total positive height.
      have hcoord := congrFun hξx (Fin.last n)
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hcoord.symm
    have hzero_last :
        Finset.sum (Finset.univ.filter (fun j : Fin k ↦ ¬ 0 < R (Fin.last n) j))
            (fun j : Fin k ↦ ξ j * R (Fin.last n) j) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j hj
      have hj' : ¬ 0 < R (Fin.last n) j := (Finset.mem_filter.mp hj).2
      have hzero : R (Fin.last n) j = 0 := (hnot_pos_iff_zero j).mp hj'
      simp [hzero]
    have hlam_sum : ∑ a : J₁, lam a = 1 := by
      -- Split the last-coordinate sum into positive-height and zero-height columns.
      have hsplit :
          ∑ j : Fin k, ξ j * R (Fin.last n) j =
            ∑ a : J₁, ξ a.1 * R (Fin.last n) a.1 := by
        calc
          ∑ j : Fin k, ξ j * R (Fin.last n) j
              = Finset.sum (Finset.univ.filter (fun j : Fin k ↦ 0 < R (Fin.last n) j))
                    (fun j : Fin k ↦ ξ j * R (Fin.last n) j)
                  + Finset.sum (Finset.univ.filter (fun j : Fin k ↦ ¬ 0 < R (Fin.last n) j))
                      (fun j : Fin k ↦ ξ j * R (Fin.last n) j) := by
                    symm
                    exact
                      Finset.sum_filter_add_sum_filter_not Finset.univ
                        (fun j : Fin k ↦ 0 < R (Fin.last n) j)
                        (fun j : Fin k ↦ ξ j * R (Fin.last n) j)
          _ = Finset.sum (Finset.univ.filter (fun j : Fin k ↦ 0 < R (Fin.last n) j))
                (fun j : Fin k ↦ ξ j * R (Fin.last n) j) := by
                  rw [hzero_last, add_zero]
          _ = ∑ a : J₁, ξ a.1 * R (Fin.last n) a.1 := by
                simpa [J₁] using
                  (Finset.sum_subtype_eq_sum_filter
                    (s := Finset.univ)
                    (p := fun j : Fin k ↦ 0 < R (Fin.last n) j)
                    (f := fun j : Fin k ↦ ξ j * R (Fin.last n) j)).symm
      have : (1 : ℝ) = ∑ a : J₁, lam a := by
        simpa [lam] using hlast_sum.trans hsplit
      simpa using this.symm
    have hrepr :
        x = ∑ a : J₁, lam a • v a + ∑ b : J₀, μ b • r b := by
      -- Split each visible coordinate into its positive-height and zero-height contributions.
      ext i
      have hcoord : x i = ∑ j : Fin k, ξ j * R i.castSucc j := by
        have hi := congrFun hξx i.castSucc
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hi.symm
      have hpos :
          Finset.sum (Finset.univ.filter (fun j : Fin k ↦ 0 < R (Fin.last n) j))
              (fun j : Fin k ↦ ξ j * R i.castSucc j)
            = ∑ a : J₁, lam a • v a i := by
        calc
          Finset.sum (Finset.univ.filter (fun j : Fin k ↦ 0 < R (Fin.last n) j))
                (fun j : Fin k ↦ ξ j * R i.castSucc j)
              = ∑ a : J₁, ξ a.1 * R i.castSucc a.1 := by
                  simpa [J₁] using
                    (Finset.sum_subtype_eq_sum_filter
                      (s := Finset.univ)
                      (p := fun j : Fin k ↦ 0 < R (Fin.last n) j)
                      (f := fun j : Fin k ↦ ξ j * R i.castSucc j)).symm
          _ = ∑ a : J₁, lam a • v a i := by
                refine Finset.sum_congr rfl ?_
                intro a ha
                have hne : R (Fin.last n) a.1 ≠ 0 := ne_of_gt a.2
                dsimp [lam, v]
                field_simp [hne]
      have hzero :
          Finset.sum (Finset.univ.filter (fun j : Fin k ↦ ¬ 0 < R (Fin.last n) j))
              (fun j : Fin k ↦ ξ j * R i.castSucc j)
            = ∑ b : J₀, μ b • r b i := by
        calc
          Finset.sum (Finset.univ.filter (fun j : Fin k ↦ ¬ 0 < R (Fin.last n) j))
                (fun j : Fin k ↦ ξ j * R i.castSucc j)
              = Finset.sum (Finset.univ.filter (fun j : Fin k ↦ R (Fin.last n) j = 0))
                  (fun j : Fin k ↦ ξ j * R i.castSucc j) := by
                    refine Finset.sum_congr ?_ ?_
                    · ext j
                      simp [hle_iff_zero j]
                    · intro j hj
                      rfl
          _ = ∑ b : J₀, ξ b.1 * R i.castSucc b.1 := by
                simpa [J₀] using
                  (Finset.sum_subtype_eq_sum_filter
                    (s := Finset.univ)
                    (p := fun j : Fin k ↦ R (Fin.last n) j = 0)
                    (f := fun j : Fin k ↦ ξ j * R i.castSucc j)).symm
          _ = ∑ b : J₀, μ b • r b i := by
                refine Finset.sum_congr rfl ?_
                intro b hb
                rfl
      calc
        x i = ∑ j : Fin k, ξ j * R i.castSucc j := hcoord
        _ = Finset.sum (Finset.univ.filter (fun j : Fin k ↦ 0 < R (Fin.last n) j))
              (fun j : Fin k ↦ ξ j * R i.castSucc j)
              + Finset.sum (Finset.univ.filter (fun j : Fin k ↦ ¬ 0 < R (Fin.last n) j))
                  (fun j : Fin k ↦ ξ j * R i.castSucc j) := by
                    symm
                    exact
                      Finset.sum_filter_add_sum_filter_not Finset.univ
                        (fun j : Fin k ↦ 0 < R (Fin.last n) j)
                        (fun j : Fin k ↦ ξ j * R i.castSucc j)
        _ = ∑ a : J₁, lam a • v a i + ∑ b : J₀, μ b • r b i := by
              rw [hpos, hzero]
        _ = (∑ a : J₁, lam a • v a + ∑ b : J₀, μ b • r b) i := by
              simp
    refine ⟨∑ a : J₁, lam a • v a, ?_, ∑ b : J₀, μ b • r b, ?_, ?_⟩
    · -- The positive-height coefficients are barycentric weights on the normalized columns.
      exact
        mem_convexHull_range_iff_exists_barycentric_weights_fintype.mpr
          ⟨lam, hlam_nonneg, hlam_sum, rfl⟩
    · -- The zero-height coefficients give a conic combination of the zero-height columns.
      convert Conic.finite_weighted_sum_mem_cone_range r μ hμ_nonneg using 1
      ext t
      simp [smul_eq_mul]
    · simp [hrepr]
  · rintro ⟨xQ, hxQ, xR, hxR, rfl⟩
    rcases mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hxQ with
      ⟨lam, hlam_nonneg, hlam_sum, hQrepr⟩
    rcases PointedCone.mem_hull_range_iff_exists_nonneg_sum.mp hxR with ⟨μ, hμ_nonneg, hRrepr⟩
    have hpos_col : ∀ a : J₁, Fin.snoc (α := fun _ ↦ ℝ) (v a) (1 : ℝ) ∈ ((matrix_cone R :
        PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
      intro a
      have hcol : (fun i : Fin (n + 1) ↦ R i a.1) ∈ ((matrix_cone R :
          PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) :=
        matrix_column_mem_matrix_cone R a.1
      have hinv_nonneg : 0 ≤ (R (Fin.last n) a.1)⁻¹ := by
        exact inv_nonneg.mpr (hlast a.1)
      have hscaled :
          (R (Fin.last n) a.1)⁻¹ • (fun i : Fin (n + 1) ↦ R i a.1) ∈ ((matrix_cone R :
            PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) :=
        PointedCone.smul_mem (matrix_cone R) hinv_nonneg hcol
      -- Normalize the positive-height generator so its last coordinate becomes `1`.
      convert hscaled using 1
      ext i
      cases i using Fin.lastCases with
      | last =>
          simp [smul_eq_mul, v, ne_of_gt a.2]
      | cast i =>
          simp [smul_eq_mul, v, div_eq_mul_inv, mul_comm]
    have hzero_col : ∀ b : J₀, Fin.snoc (α := fun _ ↦ ℝ) (r b) (0 : ℝ) ∈ ((matrix_cone R :
        PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
      intro b
      have hcol : (fun i : Fin (n + 1) ↦ R i b.1) ∈ ((matrix_cone R :
          PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) :=
        matrix_column_mem_matrix_cone R b.1
      -- Zero-height generators are already ray generators of the slice.
      convert hcol using 1
      ext i
      cases i using Fin.lastCases with
      | last =>
          simp [r, b.2]
      | cast i =>
          simp [r]
    have hQmem :
        Fin.snoc (α := fun _ ↦ ℝ) (∑ a : J₁, lam a • v a) (1 : ℝ) ∈ ((matrix_cone R :
          PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
      have hsum_mem :
          ∑ a : J₁, lam a • Fin.snoc (v a) (1 : ℝ) ∈ ((matrix_cone R :
            PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
        exact
          Submodule.sum_mem (matrix_cone R) (fun a _ ↦
            PointedCone.smul_mem (matrix_cone R) (hlam_nonneg a) (hpos_col a))
      have hsum_eq :
          ∑ a : J₁, lam a • Fin.snoc (v a) (1 : ℝ) =
            Fin.snoc (α := fun _ ↦ ℝ) (∑ a : J₁, lam a • v a) (1 : ℝ) := by
        ext i
        cases i using Fin.lastCases with
        | last =>
            simpa [hlam_sum]
        | cast i =>
            simp
      simpa [hsum_eq]
        using hsum_mem
    have hRmem :
        Fin.snoc (α := fun _ ↦ ℝ) (∑ b : J₀, μ b • r b) (0 : ℝ) ∈ ((matrix_cone R :
          PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
      have hsum_mem :
          ∑ b : J₀, μ b • Fin.snoc (r b) (0 : ℝ) ∈ ((matrix_cone R :
            PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
        exact
          Submodule.sum_mem (matrix_cone R) (fun b _ ↦
            PointedCone.smul_mem (matrix_cone R) (hμ_nonneg b) (hzero_col b))
      have hsum_eq :
          ∑ b : J₀, μ b • Fin.snoc (r b) (0 : ℝ) =
            Fin.snoc (α := fun _ ↦ ℝ) (∑ b : J₀, μ b • r b) (0 : ℝ) := by
        ext i
        cases i using Fin.lastCases with
        | last =>
            simp
        | cast i =>
            simp
      simpa [hsum_eq]
        using hsum_mem
    have hadd :
        Fin.snoc (α := fun _ ↦ ℝ) (∑ a : J₁, lam a • v a + ∑ b : J₀, μ b • r b) (1 : ℝ) ∈
          ((matrix_cone R : PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
      have hsum_mem :
          Fin.snoc (α := fun _ ↦ ℝ) (∑ a : J₁, lam a • v a) (1 : ℝ) +
            Fin.snoc (α := fun _ ↦ ℝ) (∑ b : J₀, μ b • r b) (0 : ℝ) ∈ ((matrix_cone R :
              PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) :=
        Submodule.add_mem (matrix_cone R) hQmem hRmem
      have hsnoc_add :
          Fin.snoc (α := fun _ ↦ ℝ) (∑ a : J₁, lam a • v a) (1 : ℝ) +
              Fin.snoc (α := fun _ ↦ ℝ) (∑ b : J₀, μ b • r b) (0 : ℝ) =
            Fin.snoc (α := fun _ ↦ ℝ)
              (∑ a : J₁, lam a • v a + ∑ b : J₀, μ b • r b) (1 : ℝ) := by
        ext i
        cases i using Fin.lastCases with
        | last =>
            simp
        | cast i =>
            simp
      simpa [hsnoc_add] using hsum_mem
    -- Route correction: rebuild the slice point by summing normalized vertex generators and
    -- zero-height ray generators inside `matrix_cone R`, instead of forcing a global coefficient
    -- vector on all columns.
    simpa [hQrepr, hRrepr]
      using hadd

/-- Splitting an arbitrary coefficient vector across the lifted
vertex-ray matrix yields separate visible-space vertex and ray combinations, while the last
coordinate records the total vertex weight. -/
lemma lifted_vertex_ray_matrix_mulVec_split
    {n p q : ℕ} (v : Fin p → Fin n → ℝ) (rays : Fin q → Fin n → ℝ)
    (ξ : Fin (p + q) → ℝ) :
    let lam : Fin p → ℝ := fun i ↦ ξ (Fin.castAdd q i)
    let μ : Fin q → ℝ := fun j ↦ ξ (Fin.natAdd p j)
    lifted_vertex_ray_matrix v rays *ᵥ ξ =
      Fin.snoc (∑ j, lam j • v j + ∑ j, μ j • rays j) (∑ j, lam j) := by
  let V : Matrix (Fin (n + 1)) (Fin p) ℝ :=
    fun i j ↦ Fin.lastCases (1 : ℝ) (fun i' ↦ v j i') i
  let R : Matrix (Fin (n + 1)) (Fin q) ℝ :=
    fun i j ↦ Fin.lastCases (0 : ℝ) (fun i' ↦ rays j i') i
  let lam : Fin p → ℝ := fun i ↦ ξ (Fin.castAdd q i)
  let μ : Fin q → ℝ := fun j ↦ ξ (Fin.natAdd p j)
  have hmul :=
    Matrix.submatrix_mulVec_equiv (Matrix.fromCols V R) ξ (Equiv.refl _) finSumFinEquiv.symm
  have hleft : (ξ ∘ finSumFinEquiv) ∘ Sum.inl = lam := by
    funext i
    simp [lam]
  have hright : (ξ ∘ finSumFinEquiv) ∘ Sum.inr = μ := by
    funext j
    simp [μ]
  calc
    lifted_vertex_ray_matrix v rays *ᵥ ξ = Matrix.fromCols V R *ᵥ (ξ ∘ finSumFinEquiv) := by
      ext i
      have hi := congrFun hmul i
      simpa [lifted_vertex_ray_matrix, V, R] using hi
    _ = V *ᵥ lam + R *ᵥ μ := by
          rw [Matrix.fromCols_mulVec, hleft, hright]
    _ = Fin.snoc (∑ j, lam j • v j + ∑ j, μ j • rays j) (∑ j, lam j) := by
          ext i
          cases i using Fin.lastCases with
          | last =>
              simp [V, R, Matrix.mulVec, dotProduct, lam, μ]
          | cast i =>
              simp [V, R, Matrix.mulVec, dotProduct, lam, μ, mul_comm]

/-- The `y = 1` slice of the lifted vertex-ray cone is exactly the
standard explicit `(lam, μ)` presentation with barycentric vertex coefficients and nonnegative ray
coefficients. -/
lemma mem_lifted_vertex_ray_matrix_cone_iff_exists_weights
    {n p q : ℕ}
    {v : Fin p → Fin n → ℝ}
    {rays : Fin q → Fin n → ℝ}
    {x : Fin n → ℝ} :
    Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ ((matrix_cone (lifted_vertex_ray_matrix v rays) :
        PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) ↔
      ∃ lam : Fin p → ℝ, ∃ μ : Fin q → ℝ,
        (∀ i : Fin p, 0 ≤ lam i) ∧
        (∀ j : Fin q, 0 ≤ μ j) ∧
        (∑ i, lam i = 1) ∧
        x = ∑ i, lam i • v i + ∑ j, μ j • rays j := by
  constructor
  · intro hx
    -- Split the matrix-cone witness into vertex and ray coordinates using the block structure.
    rcases mem_matrix_cone_iff.mp hx with ⟨ξ, hξ_nonneg, hξx⟩
    let lam : Fin p → ℝ := fun i ↦ ξ (Fin.castAdd q i)
    let μ : Fin q → ℝ := fun j ↦ ξ (Fin.natAdd p j)
    have hsplit := lifted_vertex_ray_matrix_mulVec_split v rays ξ
    rw [hsplit] at hξx
    refine ⟨lam, μ, ?_, ?_, ?_, ?_⟩
    · intro i
      exact hξ_nonneg (Fin.castAdd q i)
    · intro j
      exact hξ_nonneg (Fin.natAdd p j)
    · have hlast := congrFun hξx (Fin.last n)
      simpa [lam, μ] using hlast
    · ext i
      have hi := congrFun hξx i.castSucc
      simpa [lam, μ] using hi.symm
  · rintro ⟨lam, μ, hlam_nonneg, hμ_nonneg, hlam_sum, hrepr⟩
    -- Assemble the explicit coefficients back into the canonical matrix-cone witness.
    let ξ : Fin (p + q) → ℝ := Sum.elim lam μ ∘ finSumFinEquiv.symm
    refine mem_matrix_cone_iff.mpr ⟨ξ, ?_, ?_⟩
    · intro t
      classical
      cases hsplit : finSumFinEquiv.symm t with
      | inl i =>
          simpa [ξ, hsplit] using hlam_nonneg i
      | inr j =>
          simpa [ξ, hsplit] using hμ_nonneg j
    · -- The split lemma reconstructs exactly the prescribed visible and last coordinates.
      simpa [ξ, hlam_sum, hrepr] using lifted_vertex_ray_matrix_mulVec_split v rays ξ

/-- A Minkowski sum of a finite convex hull and a finitely generated cone
is exactly the `y = 1` slice of the associated lifted vertex-ray cone. -/
lemma mem_convexHull_add_cone_iff_mem_liftedCone
    {n p q : ℕ}
    {v : Fin p → Fin n → ℝ}
    {rays : Fin q → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ convexHull ℝ (Set.range v) + Conic.finitelyGeneratedCone (R := ℝ) rays ↔
      Fin.snoc (α := fun _ ↦ ℝ) x (1 : ℝ) ∈ ((matrix_cone (lifted_vertex_ray_matrix v rays) :
        PointedCone ℝ (Fin (n + 1) → ℝ)) : Set _) := by
  constructor
  · rintro ⟨xQ, hxQ, xR, hxR, rfl⟩
    rcases mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hxQ with
      ⟨lam, hlam_nonneg, hlam_sum, hQrepr⟩
    rcases PointedCone.mem_hull_range_iff_exists_nonneg_sum.mp hxR with ⟨μ, hμ_nonneg, hRrepr⟩
    -- Match both summands to the same explicit `(lam, μ)` normal form.
    refine mem_lifted_vertex_ray_matrix_cone_iff_exists_weights.mpr
      ⟨lam, μ, hlam_nonneg, hμ_nonneg, hlam_sum, ?_⟩
    simp [hQrepr, hRrepr]
  · intro hx
    rcases mem_lifted_vertex_ray_matrix_cone_iff_exists_weights.mp hx with
      ⟨lam, μ, hlam_nonneg, hμ_nonneg, hlam_sum, hrepr⟩
    -- Repackage the explicit coefficient witness as a convex-hull point plus a conic point.
    refine ⟨∑ i, lam i • v i, ?_, ∑ j, μ j • rays j, ?_, ?_⟩
    · exact mem_convexHull_range_iff_exists_barycentric_weights_fintype.mpr
        ⟨lam, hlam_nonneg, hlam_sum, rfl⟩
    · exact PointedCone.mem_hull_range_iff_exists_nonneg_sum.mpr ⟨μ, hμ_nonneg, rfl⟩
    · simp [hrepr]
