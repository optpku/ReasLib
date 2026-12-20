/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import ReasLib.Combinatorics.SimpleGraph.GridGraph
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import ReasLib.Combinatorics.SimpleGraph.Degree
public import ReasLib.LinearAlgebra.Matrix.Toeplitz
public import ReasLib.LinearAlgebra.Matrix.Circulant

import Mathlib.Algebra.Order.Star.Real

/-!
# Discrete Laplacians on rectangular grids

The homogeneous Neumann negative Laplacian is the graph Laplacian of
the product of two paths. It is positive semidefinite, with kernel exactly
the constant grid functions when both dimensions are positive. The
homogeneous Dirichlet negative Laplacian has a five-point stencil with
diagonal entries equal to four. It adds a diagonal correction of four
minus the vertex degree to the graph Laplacian and is positive definite
on nonempty grids.

When both dimensions are positive and one exceeds two, neither matrix
is block circulant with circulant blocks. Adjacent and wrap-around pairs
can have the same modular displacement and different stencil entries.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 5.
-/

public section

namespace Matrix

/-- The negative discrete Laplacian with homogeneous Neumann boundary conditions on
the `n_y × n_x` grid, realized as the rectangular path-product grid graph Laplacian. -/
noncomputable def neumannLaplacian (n_x n_y : ℕ) :
    Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ :=
  (gridGraph n_x n_y).lapMatrix ℝ

/-- The Neumann discrete Laplacian agrees with the rectangular path-product grid graph
Laplacian. -/
theorem neumannLaplacian_eqGridLapMatrix (n_x n_y : ℕ) :
    Matrix.neumannLaplacian n_x n_y =
      (gridGraph n_x n_y).lapMatrix ℝ := by
  simp [neumannLaplacian]

/-- The constant-one vector belongs to the kernel of the Neumann discrete Laplacian. -/
theorem neumannLaplacian_mulVecOne_eqZero (n_x n_y : ℕ) :
    Matrix.mulVec (Matrix.neumannLaplacian n_x n_y) (fun _ ↦ (1 : ℝ)) = 0 := by
  exact (gridGraph n_x n_y).lapMatrix_mulVec_one_eq_zero ℝ

/-- The Neumann discrete Laplacian is positive semidefinite. -/
theorem neumannLaplacian_posSemidef (n_x n_y : ℕ) :
    Matrix.PosSemidef (Matrix.neumannLaplacian n_x n_y) := by
  simpa [neumannLaplacian] using
    (gridGraph n_x n_y).posSemidef_lapMatrix ℝ

/-- The kernel of the Neumann discrete Laplacian consists exactly of the constant
grid functions, provided both grid directions are nonempty. -/
theorem neumannLaplacian_mulVecEqZero_iffExistsConst {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (x : Fin n_y × Fin n_x → ℝ) :
    Matrix.mulVec (Matrix.neumannLaplacian n_x n_y) x = 0 ↔ ∃ c : ℝ, x = fun _ ↦ c := by
  constructor
  · intro hx
    have hgrid :
        Matrix.mulVec ((gridGraph n_x n_y).lapMatrix ℝ) x = 0 := by
      simpa [neumannLaplacian] using hx
    have hreachable :
        ∀ p q : Fin n_y × Fin n_x, x p = x q := by
      have hreachable' :
          ∀ p q : Fin n_y × Fin n_x, (gridGraph n_x n_y).Reachable p q → x p = x q :=
        ((gridGraph n_x n_y).lapMatrix_mulVec_eq_zero_iff_forall_reachable (x := x)).mp hgrid
      exact fun p q ↦ hreachable' p q ((gridGraph_connected h_x h_y).preconnected p q)
    let origin : Fin n_y × Fin n_x := (⟨0, h_y⟩, ⟨0, h_x⟩)
    refine ⟨x origin, funext fun p ↦ ?_⟩
    exact hreachable p origin
  · rintro ⟨c, rfl⟩
    rw [show (fun _ ↦ c) = c • fun _ ↦ (1 : ℝ) by
      ext p
      simp]
    rw [Matrix.mulVec_smul]
    simp [neumannLaplacian_mulVecOne_eqZero]

/-- The five-point stencil kernel of the negative discrete Laplacian with
homogeneous Dirichlet boundary conditions. -/
@[expose]
def dirichletGridLaplacianKernel : ℤ → ℤ → ℝ
  | 0, 0 => 4
  | 1, 0 => -1
  | -1, 0 => -1
  | 0, 1 => -1
  | 0, -1 => -1
  | _, _ => 0

/-- The negative discrete Laplacian with homogeneous Dirichlet boundary conditions on
the `n_y × n_x` interior grid, realized as an HTTB matrix. -/
@[expose]
def dirichletGridLaplacian (n_x n_y : ℕ) :
    Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ :=
  Matrix.bttb n_x n_y dirichletGridLaplacianKernel

/-- The Dirichlet stencil entry at `(j, i), (l, k)` uses the signed offsets
`i - k` and `j - l`, in that order. -/
theorem dirichletGridLaplacian_apply (n_x n_y : ℕ)
    (j l : Fin n_y) (i k : Fin n_x) :
    Matrix.dirichletGridLaplacian n_x n_y (j, i) (l, k) =
      Matrix.dirichletGridLaplacianKernel
        (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ))
        (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) := by
  simp [Matrix.dirichletGridLaplacian, Matrix.bttb_apply]

/-- The diagonal entries of `Matrix.dirichletGridLaplacian` are `4`. -/
theorem dirichletGridLaplacian_apply_self (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x) :
    Matrix.dirichletGridLaplacian n_x n_y ji ji = 4 := by
  rcases ji with ⟨j, i⟩
  simp [Matrix.dirichletGridLaplacian_apply, Matrix.dirichletGridLaplacianKernel]

/-- The Dirichlet boundary correction at a grid vertex is `4` minus its degree. -/
@[expose]
noncomputable def dirichletGridBoundaryWeight (n_x n_y : ℕ) : Fin n_y × Fin n_x → ℝ :=
  fun ji ↦ 4 - (((gridGraph n_x n_y).degree ji : ℝ))

/-- Away from the diagonal, the stencil entry is `-1` exactly on grid
adjacencies and `0` otherwise. -/
theorem dirichletGridLaplacian_apply_offDiag (n_x n_y : ℕ)
    (j l : Fin n_y) (i k : Fin n_x) (hneq : (j, i) ≠ (l, k)) :
    Matrix.dirichletGridLaplacian n_x n_y (j, i) (l, k) =
      if (gridGraph n_x n_y).Adj (j, i) (l, k) then -1 else 0 := by
  classical
  by_cases hadj : (gridGraph n_x n_y).Adj (j, i) (l, k)
  · rw [ite_eq_left hadj, dirichletGridLaplacian_apply]
    rw [gridGraph, SimpleGraph.boxProd_adj] at hadj
    rcases hadj with ⟨hjl, hik⟩ | ⟨hjl, hik⟩
    · rw [SimpleGraph.pathGraph_adj] at hjl
      cases hik
      rcases hjl with hjl | hjl
      · have hdx : (((i : ℕ) : ℤ) - ((i : ℕ) : ℤ)) = 0 := by
          norm_num
        have hdy : (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) = -1 := by
          have hjl' : (((j : ℕ) : ℤ) + 1) = ((l : ℕ) : ℤ) := by
            exact_mod_cast hjl
          linarith
        simp [Matrix.dirichletGridLaplacianKernel, hdy]
      · have hdx : (((i : ℕ) : ℤ) - ((i : ℕ) : ℤ)) = 0 := by
          norm_num
        have hdy : (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) = 1 := by
          have hjl' : (((l : ℕ) : ℤ) + 1) = ((j : ℕ) : ℤ) := by
            exact_mod_cast hjl
          linarith
        simp [Matrix.dirichletGridLaplacianKernel, hdy]
    · cases hik
      rw [SimpleGraph.pathGraph_adj] at hjl
      rcases hjl with hik | hik
      · have hdx : (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) = -1 := by
          have hik' : (((i : ℕ) : ℤ) + 1) = ((k : ℕ) : ℤ) := by
            exact_mod_cast hik
          linarith
        have hdy : (((j : ℕ) : ℤ) - ((j : ℕ) : ℤ)) = 0 := by
          norm_num
        simp [Matrix.dirichletGridLaplacianKernel, hdx]
      · have hdx : (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) = 1 := by
          have hik' : (((k : ℕ) : ℤ) + 1) = ((i : ℕ) : ℤ) := by
            exact_mod_cast hik
          linarith
        have hdy : (((j : ℕ) : ℤ) - ((j : ℕ) : ℤ)) = 0 := by
          norm_num
        simp [Matrix.dirichletGridLaplacianKernel, hdx]
  · rw [ite_eq_right hadj]
    by_cases hj : j = l
    · by_cases hi : i = k
      · exact (hneq (by cases hj; cases hi; rfl)).elim
      · have hdy : (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) = 0 := by
          omega
        have hdx0 : (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ≠ 0 := by
          omega
        have hnotx : ¬ (SimpleGraph.pathGraph n_x).Adj i k := by
          intro hik
          apply hadj
          rw [gridGraph, SimpleGraph.boxProd_adj]
          exact Or.inr ⟨hik, hj⟩
        rw [SimpleGraph.pathGraph_adj] at hnotx
        have hdx1 : (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ≠ 1 := by
          intro hdx
          apply hnotx
          right
          omega
        have hdxm1 : (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ≠ -1 := by
          intro hdx
          apply hnotx
          left
          omega
        rw [dirichletGridLaplacian_apply]
        simp [Matrix.dirichletGridLaplacianKernel, hdy, hdx0, hdx1, hdxm1]
    · by_cases hi : i = k
      · have hdx : (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) = 0 := by
          omega
        have hdy0 : (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) ≠ 0 := by
          omega
        have hnoty : ¬ (SimpleGraph.pathGraph n_y).Adj j l := by
          intro hik
          apply hadj
          rw [gridGraph, SimpleGraph.boxProd_adj]
          exact Or.inl ⟨hik, hi⟩
        rw [SimpleGraph.pathGraph_adj] at hnoty
        have hdy1 : (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) ≠ 1 := by
          intro hdy
          apply hnoty
          right
          omega
        have hdym1 : (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) ≠ -1 := by
          intro hdy
          apply hnoty
          left
          omega
        rw [dirichletGridLaplacian_apply]
        simp [Matrix.dirichletGridLaplacianKernel, hdx, hdy0, hdy1, hdym1]
      · have hdx0 : (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ)) ≠ 0 := by
          omega
        have hdy0 : (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)) ≠ 0 := by
          omega
        rw [dirichletGridLaplacian_apply]
        simp [Matrix.dirichletGridLaplacianKernel, hdx0, hdy0]

/-- At the grid vertex `(j, i)`, the Dirichlet boundary weight is `4` minus the
vertex degree. -/
theorem dirichletGridBoundaryWeight_apply (n_x n_y : ℕ) (j : Fin n_y) (i : Fin n_x) :
    dirichletGridBoundaryWeight n_x n_y (j, i) =
      4 - (((gridGraph n_x n_y).degree (j, i) : ℝ)) := by
  rfl

/-- The diagonal boundary correction contributes `4 - degree` at each
interior vertex. -/
private theorem dirichletGridBoundaryDiagonal_apply_self (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x) :
    Matrix.diagonal (dirichletGridBoundaryWeight n_x n_y) ji ji =
      4 - (((gridGraph n_x n_y).degree ji : ℝ)) := by
  rcases ji with ⟨j, i⟩
  -- Reduce the diagonal matrix entry to the already-normalized boundary weight formula.
  rw [Matrix.diagonal_apply_eq]
  simpa using dirichletGridBoundaryWeight_apply n_x n_y j i

/-- The diagonal entry of the rectangular grid graph Laplacian at a vertex equals its degree. -/
theorem gridGraph_lapMatrix_apply_self (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x) :
    (gridGraph n_x n_y).lapMatrix ℝ ji ji = (gridGraph n_x n_y).degree ji := by
  -- The diagonal adjacency entry vanishes by irreflexivity.
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  simpa using
    SimpleGraph.degree_eq_of_neighborFintype
      (G := gridGraph n_x n_y)
      (v := ji)
      (Subtype.fintype (Membership.mem ((gridGraph n_x n_y).neighborSet ji)))
      (SimpleGraph.boxProdFintypeNeighborSet
        (G := SimpleGraph.pathGraph n_y)
        (H := SimpleGraph.pathGraph n_x)
        (x := ji))

/-- On the diagonal, the grid Laplacian and boundary correction sum to
the stencil value `4`. -/
private theorem gridLapMatrix_add_dirichletBoundaryDiagonal_apply_self (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x) :
    ((gridGraph n_x n_y).lapMatrix ℝ +
        Matrix.diagonal (dirichletGridBoundaryWeight n_x n_y)) ji ji = 4 := by
  -- Combine the diagonal Laplacian contribution with the diagonal boundary correction.
  rw [Matrix.add_apply, gridGraph_lapMatrix_apply_self,
    dirichletGridBoundaryDiagonal_apply_self]
  nlinarith

/-- `Matrix.dirichletGridLaplacian` is the product-grid graph Laplacian
plus the diagonal boundary correction `4 - degree`. -/
theorem dirichletGridLaplacian_eq_lapMatrix_add_diagonal (n_x n_y : ℕ) :
    Matrix.dirichletGridLaplacian n_x n_y =
      (gridGraph n_x n_y).lapMatrix ℝ +
        Matrix.diagonal (dirichletGridBoundaryWeight n_x n_y) := by
  classical
  -- Normalize the concrete stencil entry-by-entry to the graph Laplacian plus diagonal form.
  ext a b
  rcases a with ⟨j, i⟩
  rcases b with ⟨l, k⟩
  by_cases h : (j, i) = (l, k)
  · cases h
    rw [dirichletGridLaplacian_apply_self]
    symm
    -- On the diagonal, both sides are the same `4`-valued stencil entry.
    exact gridLapMatrix_add_dirichletBoundaryDiagonal_apply_self n_x n_y (j, i)
  · rw [dirichletGridLaplacian_apply_offDiag n_x n_y j l i k h]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
      gridGraph, h]
    split_ifs <;> norm_num

/-- Every boundary correction weight is nonnegative. -/
theorem dirichletGridBoundaryWeight_nonneg (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x) :
    0 ≤ dirichletGridBoundaryWeight n_x n_y ji := by
  rcases ji with ⟨j, i⟩
  rw [dirichletGridBoundaryWeight_apply, gridGraph_degree]
  have hdegree :
      (SimpleGraph.pathGraph n_y).degree j + (SimpleGraph.pathGraph n_x).degree i ≤ 4 :=
    add_le_add (SimpleGraph.degree_pathGraph_le_two n_y j)
      (SimpleGraph.degree_pathGraph_le_two n_x i)
  exact sub_nonneg.mpr (by exact_mod_cast hdegree)

/-- The boundary correction is strictly positive at the origin vertex
once both grid side lengths are positive. -/
theorem dirichletGridBoundaryWeight_pos_origin {n_x n_y : ℕ} (hx : 0 < n_x) (hy : 0 < n_y) :
    let origin : Fin n_y × Fin n_x := (⟨0, hy⟩, ⟨0, hx⟩)
    0 < dirichletGridBoundaryWeight n_x n_y origin := by
  dsimp
  rw [dirichletGridBoundaryWeight_apply, gridGraph_degree]
  have hdegree :
      (SimpleGraph.pathGraph n_y).degree ⟨0, hy⟩ +
        (SimpleGraph.pathGraph n_x).degree ⟨0, hx⟩ ≤ 2 :=
    add_le_add (SimpleGraph.degree_pathGraph_zero_le_one hy)
      (SimpleGraph.degree_pathGraph_zero_le_one hx)
  have hdegree' :
      (((SimpleGraph.pathGraph n_y).degree ⟨0, hy⟩ +
        (SimpleGraph.pathGraph n_x).degree ⟨0, hx⟩ : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast hdegree
  linarith

/-- The Dirichlet discrete Laplacian is symmetric. -/
theorem dirichletGridLaplacian_isSymm (n_x n_y : ℕ) :
    Matrix.IsSymm (Matrix.dirichletGridLaplacian n_x n_y) := by
  simpa [dirichletGridLaplacian_eq_lapMatrix_add_diagonal] using
    ((gridGraph n_x n_y).isSymm_lapMatrix (R := ℝ)).add (Matrix.isSymm_diagonal _)

/-- The Dirichlet discrete Laplacian is positive semidefinite. -/
theorem dirichletGridLaplacian_posSemidef (n_x n_y : ℕ) :
    Matrix.PosSemidef (Matrix.dirichletGridLaplacian n_x n_y) := by
  classical
  -- Rewrite to the graph-Laplacian plus diagonal boundary correction and show each summand is
  -- positive semidefinite separately.
  have hgrid : Matrix.PosSemidef ((gridGraph n_x n_y).lapMatrix ℝ) :=
    (gridGraph n_x n_y).posSemidef_lapMatrix ℝ
  have hdiag :
      Matrix.PosSemidef (Matrix.diagonal (dirichletGridBoundaryWeight n_x n_y)) := by
    refine Matrix.PosSemidef.diagonal ?_
    intro ji
    exact dirichletGridBoundaryWeight_nonneg n_x n_y ji
  simpa [dirichletGridLaplacian_eq_lapMatrix_add_diagonal] using hgrid.add hdiag

/-- The Dirichlet discrete Laplacian is positive definite. -/
theorem dirichletGridLaplacian_posDef (n_x n_y : ℕ) :
    Matrix.PosDef (Matrix.dirichletGridLaplacian n_x n_y) := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · -- Positive definiteness is proved over `ℝ`, so symmetry is the needed Hermitian input.
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, dirichletGridLaplacian_isSymm]
  · intro x hx
    let G := gridGraph n_x n_y
    let D := Matrix.diagonal (dirichletGridBoundaryWeight n_x n_y)
    -- A nonzero vector forces both grid dimensions to be positive, so the origin vertex exists.
    have hxPos : 0 < n_x := by
      by_contra hxPos
      have hxZero : n_x = 0 := Nat.eq_zero_of_not_pos hxPos
      apply hx
      ext ji
      exact Fin.elim0 (hxZero ▸ ji.2)
    have hyPos : 0 < n_y := by
      by_contra hyPos
      have hyZero : n_y = 0 := Nat.eq_zero_of_not_pos hyPos
      apply hx
      ext ji
      exact Fin.elim0 (hyZero ▸ ji.1)
    have hgrid : Matrix.PosSemidef (G.lapMatrix ℝ) := G.posSemidef_lapMatrix ℝ
    have hdiag : Matrix.PosSemidef D := by
      refine Matrix.PosSemidef.diagonal ?_
      intro ji
      simpa [D] using dirichletGridBoundaryWeight_nonneg n_x n_y ji
    have hnonneg :
        0 ≤ star x ⬝ᵥ (Matrix.dirichletGridLaplacian n_x n_y *ᵥ x) :=
      (dirichletGridLaplacian_posSemidef n_x n_y).dotProduct_mulVec_nonneg x
    have hne :
        star x ⬝ᵥ (Matrix.dirichletGridLaplacian n_x n_y *ᵥ x) ≠ 0 := by
      intro hzero
      have hsplit :
          star x ⬝ᵥ (Matrix.dirichletGridLaplacian n_x n_y *ᵥ x) =
            star x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + star x ⬝ᵥ (D *ᵥ x) := by
        -- Expand the decomposition at the quadratic-form level once, then work with the two
        -- nonnegative summands separately.
        have hdecomp :=
          congrArg
            (fun A : Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ =>
              star x ⬝ᵥ (A *ᵥ x))
            (dirichletGridLaplacian_eq_lapMatrix_add_diagonal n_x n_y)
        simpa [G, D, Matrix.add_mulVec, dotProduct_add] using hdecomp
      let qGrid : ℝ := star x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)
      let qDiag : ℝ := star x ⬝ᵥ (D *ᵥ x)
      have hqGridNonneg : 0 ≤ qGrid := by
        simpa [qGrid] using hgrid.dotProduct_mulVec_nonneg x
      have hqDiagNonneg : 0 ≤ qDiag := by
        simpa [qDiag] using hdiag.dotProduct_mulVec_nonneg x
      have hsumZero : qGrid + qDiag = 0 := by
        calc
          qGrid + qDiag = star x ⬝ᵥ (Matrix.dirichletGridLaplacian n_x n_y *ᵥ x) := by
            simpa [qGrid, qDiag] using hsplit.symm
          _ = 0 := hzero
      have hqGrid : qGrid = 0 := by
        linarith
      have hqDiag : qDiag = 0 := by
        linarith
      have hgridMulVecZero : G.lapMatrix ℝ *ᵥ x = 0 := by
        exact (hgrid.dotProduct_mulVec_zero_iff (x := x)).mp hqGrid
      have hdiagMulVecZero : D *ᵥ x = 0 := by
        exact (hdiag.dotProduct_mulVec_zero_iff (x := x)).mp hqDiag
      have hreachable :
          ∀ i j : Fin n_y × Fin n_x, G.Reachable i j → x i = x j :=
        (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable (x := x)).mp hgridMulVecZero
      have hconnected : G.Connected := gridGraph_connected hxPos hyPos
      let origin : Fin n_y × Fin n_x := (⟨0, hyPos⟩, ⟨0, hxPos⟩)
      have horigin :
          x origin = 0 := by
        have horiginMul : dirichletGridBoundaryWeight n_x n_y origin * x origin = 0 := by
          simpa [D, origin, Matrix.mulVec_diagonal] using congrFun hdiagMulVecZero origin
        exact (mul_eq_zero.mp horiginMul).resolve_left
          (ne_of_gt (by simpa [origin] using dirichletGridBoundaryWeight_pos_origin hxPos hyPos))
      apply hx
      funext ji
      exact (hreachable ji origin (hconnected.preconnected ji origin)).trans horigin
    exact lt_of_le_of_ne hnonneg hne.symm

/-- On a rectangular grid of width greater than two and positive height, the
Dirichlet stencil distinguishes an adjacent horizontal pair from the wrap-around pair,
although the pairs have the same modular displacement. -/
private theorem dirichletGridLaplacian_ne_bccb_of_x {n_x n_y : ℕ}
    (h_x : 2 < n_x) (h_y : 0 < n_y) (c : Matrix (Fin n_x) (Fin n_y) ℝ) :
    Matrix.dirichletGridLaplacian n_x n_y ≠ Matrix.bccb c := by
  obtain ⟨m, rfl⟩ : ∃ m, n_x = m + 3 := by
    exact ⟨n_x - 3, by omega⟩
  intro h_eq
  let j0 : Fin n_y := ⟨0, h_y⟩
  have h_periodic :
      Matrix.bccb c (j0, (1 : Fin (m + 3))) (j0, 0) =
        Matrix.bccb c (j0, 0) (j0, Fin.last (m + 2)) := by
    apply Matrix.bccb_apply_eq_of_sub_eq_sub c
    · calc
        (1 : Fin (m + 3)) - 0 = (1 : Fin (m + 3)) := by simp
        _ = -Fin.last (m + 2) := by simp
        _ = 0 - Fin.last (m + 2) := by simp
    · rfl
  have h_left : Matrix.dirichletGridLaplacian (m + 3) n_y (j0, (1 : Fin (m + 3))) (j0, 0) = -1 := by
    have hneq : (j0, (1 : Fin (m + 3))) ≠ (j0, 0) := by
      intro hji
      have : (1 : Fin (m + 3)) = 0 := congrArg Prod.snd hji
      simp at this
    rw [Matrix.dirichletGridLaplacian_apply_offDiag (m + 3) n_y j0 j0 (1 : Fin (m + 3)) 0 hneq]
    have hadj : (Matrix.gridGraph (m + 3) n_y).Adj (j0, (1 : Fin (m + 3))) (j0, 0) := by
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj]
      refine Or.inr ⟨?_, rfl⟩
      rw [SimpleGraph.pathGraph_adj]
      right
      rfl
    rw [ite_eq_left hadj]
  have h_right :
      Matrix.dirichletGridLaplacian (m + 3) n_y (j0, 0) (j0, Fin.last (m + 2)) = 0 := by
    have hneq : (j0, (0 : Fin (m + 3))) ≠ (j0, Fin.last (m + 2)) := by
      intro hji
      have : (0 : Fin (m + 3)) = Fin.last (m + 2) := congrArg Prod.snd hji
      simp at this
    rw [Matrix.dirichletGridLaplacian_apply_offDiag (m + 3) n_y j0 j0 0 (Fin.last (m + 2)) hneq]
    have hnotadj :
        ¬ (Matrix.gridGraph (m + 3) n_y).Adj (j0, (0 : Fin (m + 3))) (j0, Fin.last (m + 2)) := by
      have hnotadjLast :
          ¬ (SimpleGraph.pathGraph (m + 3)).Adj (0 : Fin (m + 3)) (Fin.last (m + 2)) := by
        rw [SimpleGraph.pathGraph_adj]
        simp [Fin.last]
      intro hadj
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨hyAdj, _⟩ | ⟨hxAdj, _⟩
      · exact hyAdj.ne rfl
      · exact hnotadjLast hxAdj
    rw [ite_eq_right hnotadj]
  have h_dirichlet :
      Matrix.dirichletGridLaplacian (m + 3) n_y (j0, (1 : Fin (m + 3))) (j0, 0) =
        Matrix.dirichletGridLaplacian (m + 3) n_y (j0, 0) (j0, Fin.last (m + 2)) := by
    calc
      Matrix.dirichletGridLaplacian (m + 3) n_y (j0, (1 : Fin (m + 3))) (j0, 0) =
          Matrix.bccb c (j0, (1 : Fin (m + 3))) (j0, 0) := by
            exact congrArg (fun M ↦ M (j0, (1 : Fin (m + 3))) (j0, 0)) h_eq
      _ = Matrix.bccb c (j0, 0) (j0, Fin.last (m + 2)) := h_periodic
      _ = Matrix.dirichletGridLaplacian (m + 3) n_y (j0, 0) (j0, Fin.last (m + 2)) := by
            exact congrArg (fun M ↦ M (j0, 0) (j0, Fin.last (m + 2))) h_eq |>.symm
  rw [h_left, h_right] at h_dirichlet
  norm_num at h_dirichlet

/-- On a rectangular grid of height greater than two and positive width, the
Dirichlet stencil distinguishes an adjacent vertical pair from the wrap-around pair,
although the pairs have the same modular displacement. -/
private theorem dirichletGridLaplacian_ne_bccb_of_y {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 2 < n_y) (c : Matrix (Fin n_x) (Fin n_y) ℝ) :
    Matrix.dirichletGridLaplacian n_x n_y ≠ Matrix.bccb c := by
  obtain ⟨m, rfl⟩ : ∃ m, n_y = m + 3 := by
    exact ⟨n_y - 3, by omega⟩
  intro h_eq
  let j0 : Fin (m + 3) := 0
  let i0 : Fin n_x := ⟨0, h_x⟩
  have h_periodic :
      Matrix.bccb c ((1 : Fin (m + 3)), i0) (j0, i0) =
        Matrix.bccb c (j0, i0) (Fin.last (m + 2), i0) := by
    apply Matrix.bccb_apply_eq_of_sub_eq_sub c
    · rfl
    · calc
        (1 : Fin (m + 3)) - 0 = (1 : Fin (m + 3)) := by simp
        _ = -Fin.last (m + 2) := by simp
        _ = 0 - Fin.last (m + 2) := by simp
  have h_left : Matrix.dirichletGridLaplacian n_x (m + 3) ((1 : Fin (m + 3)), i0) (j0, i0) = -1 := by
    have hneq : ((1 : Fin (m + 3)), i0) ≠ (j0, i0) := by
      intro hji
      have : (1 : Fin (m + 3)) = 0 := congrArg Prod.fst hji
      simp at this
    rw [Matrix.dirichletGridLaplacian_apply_offDiag n_x (m + 3) (1 : Fin (m + 3)) j0 i0 i0 hneq]
    have hadj : (Matrix.gridGraph n_x (m + 3)).Adj ((1 : Fin (m + 3)), i0) (j0, i0) := by
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj]
      refine Or.inl ⟨?_, rfl⟩
      dsimp [j0]
      rw [SimpleGraph.pathGraph_adj]
      right
      rfl
    rw [ite_eq_left hadj]
  have h_right :
      Matrix.dirichletGridLaplacian n_x (m + 3) (j0, i0) (Fin.last (m + 2), i0) = 0 := by
    have hneq : (j0, i0) ≠ (Fin.last (m + 2), i0) := by
      intro hji
      have : (0 : Fin (m + 3)) = Fin.last (m + 2) := congrArg Prod.fst hji
      simp at this
    rw [Matrix.dirichletGridLaplacian_apply_offDiag n_x (m + 3) j0 (Fin.last (m + 2)) i0 i0 hneq]
    have hnotadj :
        ¬ (Matrix.gridGraph n_x (m + 3)).Adj (j0, i0) (Fin.last (m + 2), i0) := by
      have hnotadjLast :
          ¬ (SimpleGraph.pathGraph (m + 3)).Adj (0 : Fin (m + 3)) (Fin.last (m + 2)) := by
        rw [SimpleGraph.pathGraph_adj]
        simp [Fin.last]
      intro hadj
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨hyAdj, _⟩ | ⟨hxAdj, _⟩
      · exact hnotadjLast hyAdj
      · exact hxAdj.ne rfl
    rw [ite_eq_right hnotadj]
  have h_dirichlet :
      Matrix.dirichletGridLaplacian n_x (m + 3) ((1 : Fin (m + 3)), i0) (j0, i0) =
        Matrix.dirichletGridLaplacian n_x (m + 3) (j0, i0) (Fin.last (m + 2), i0) := by
    calc
      Matrix.dirichletGridLaplacian n_x (m + 3) ((1 : Fin (m + 3)), i0) (j0, i0) =
          Matrix.bccb c ((1 : Fin (m + 3)), i0) (j0, i0) := by
            exact congrArg (fun M ↦ M ((1 : Fin (m + 3)), i0) (j0, i0)) h_eq
      _ = Matrix.bccb c (j0, i0) (Fin.last (m + 2), i0) := h_periodic
      _ = Matrix.dirichletGridLaplacian n_x (m + 3) (j0, i0) (Fin.last (m + 2), i0) := by
            exact congrArg (fun M ↦ M (j0, i0) (Fin.last (m + 2), i0)) h_eq |>.symm
  rw [h_left, h_right] at h_dirichlet
  norm_num at h_dirichlet

/-- On a rectangular grid of width greater than two and positive height, the
Neumann stencil distinguishes an adjacent horizontal pair from the wrap-around pair,
although the pairs have the same modular displacement. -/
private theorem neumannLaplacian_ne_bccb_of_x {n_x n_y : ℕ}
    (h_x : 2 < n_x) (h_y : 0 < n_y) (c : Matrix (Fin n_x) (Fin n_y) ℝ) :
    Matrix.neumannLaplacian n_x n_y ≠ Matrix.bccb c := by
  obtain ⟨m, rfl⟩ : ∃ m, n_x = m + 3 := by
    exact ⟨n_x - 3, by omega⟩
  intro h_eq
  let j0 : Fin n_y := ⟨0, h_y⟩
  have h_periodic :
      Matrix.bccb c (j0, (1 : Fin (m + 3))) (j0, 0) =
        Matrix.bccb c (j0, 0) (j0, Fin.last (m + 2)) := by
    apply Matrix.bccb_apply_eq_of_sub_eq_sub c
    · calc
        (1 : Fin (m + 3)) - 0 = (1 : Fin (m + 3)) := by simp
        _ = -Fin.last (m + 2) := by simp
        _ = 0 - Fin.last (m + 2) := by simp
    · rfl
  have h_left : Matrix.neumannLaplacian (m + 3) n_y (j0, (1 : Fin (m + 3))) (j0, 0) = -1 := by
    have hneq : (j0, (1 : Fin (m + 3))) ≠ (j0, 0) := by
      intro hji
      have : (1 : Fin (m + 3)) = 0 := congrArg Prod.snd hji
      simp at this
    have hadj : (Matrix.gridGraph (m + 3) n_y).Adj (j0, (1 : Fin (m + 3))) (j0, 0) := by
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj]
      refine Or.inr ⟨?_, rfl⟩
      rw [SimpleGraph.pathGraph_adj]
      right
      rfl
    rw [Matrix.neumannLaplacian_eqGridLapMatrix, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hneq,
      SimpleGraph.adjMatrix_apply, ite_eq_left hadj]
    norm_num
  have h_right :
      Matrix.neumannLaplacian (m + 3) n_y (j0, 0) (j0, Fin.last (m + 2)) = 0 := by
    have hneq : (j0, (0 : Fin (m + 3))) ≠ (j0, Fin.last (m + 2)) := by
      intro hji
      have : (0 : Fin (m + 3)) = Fin.last (m + 2) := congrArg Prod.snd hji
      simp at this
    have hnotadj :
        ¬ (Matrix.gridGraph (m + 3) n_y).Adj (j0, (0 : Fin (m + 3))) (j0, Fin.last (m + 2)) := by
      have hnotadjLast :
          ¬ (SimpleGraph.pathGraph (m + 3)).Adj (0 : Fin (m + 3)) (Fin.last (m + 2)) := by
        rw [SimpleGraph.pathGraph_adj]
        simp [Fin.last]
      intro hadj
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨hyAdj, _⟩ | ⟨hxAdj, _⟩
      · exact hyAdj.ne rfl
      · exact hnotadjLast hxAdj
    rw [Matrix.neumannLaplacian_eqGridLapMatrix, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hneq,
      SimpleGraph.adjMatrix_apply, ite_eq_right hnotadj]
    norm_num
  have h_neumann :
      Matrix.neumannLaplacian (m + 3) n_y (j0, (1 : Fin (m + 3))) (j0, 0) =
        Matrix.neumannLaplacian (m + 3) n_y (j0, 0) (j0, Fin.last (m + 2)) := by
    calc
      Matrix.neumannLaplacian (m + 3) n_y (j0, (1 : Fin (m + 3))) (j0, 0) =
          Matrix.bccb c (j0, (1 : Fin (m + 3))) (j0, 0) := by
            exact congrArg (fun M ↦ M (j0, (1 : Fin (m + 3))) (j0, 0)) h_eq
      _ = Matrix.bccb c (j0, 0) (j0, Fin.last (m + 2)) := h_periodic
      _ = Matrix.neumannLaplacian (m + 3) n_y (j0, 0) (j0, Fin.last (m + 2)) := by
            exact congrArg (fun M ↦ M (j0, 0) (j0, Fin.last (m + 2))) h_eq |>.symm
  rw [h_left, h_right] at h_neumann
  norm_num at h_neumann

/-- On a rectangular grid of height greater than two and positive width, the
Neumann stencil distinguishes an adjacent vertical pair from the wrap-around pair,
although the pairs have the same modular displacement. -/
private theorem neumannLaplacian_ne_bccb_of_y {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 2 < n_y) (c : Matrix (Fin n_x) (Fin n_y) ℝ) :
    Matrix.neumannLaplacian n_x n_y ≠ Matrix.bccb c := by
  obtain ⟨m, rfl⟩ : ∃ m, n_y = m + 3 := by
    exact ⟨n_y - 3, by omega⟩
  intro h_eq
  let j0 : Fin (m + 3) := 0
  let i0 : Fin n_x := ⟨0, h_x⟩
  have h_periodic :
      Matrix.bccb c ((1 : Fin (m + 3)), i0) (j0, i0) =
        Matrix.bccb c (j0, i0) (Fin.last (m + 2), i0) := by
    apply Matrix.bccb_apply_eq_of_sub_eq_sub c
    · rfl
    · calc
        (1 : Fin (m + 3)) - 0 = (1 : Fin (m + 3)) := by simp
        _ = -Fin.last (m + 2) := by simp
        _ = 0 - Fin.last (m + 2) := by simp
  have h_left : Matrix.neumannLaplacian n_x (m + 3) ((1 : Fin (m + 3)), i0) (j0, i0) = -1 := by
    have hneq : ((1 : Fin (m + 3)), i0) ≠ (j0, i0) := by
      intro hji
      have : (1 : Fin (m + 3)) = 0 := congrArg Prod.fst hji
      simp at this
    have hadj : (Matrix.gridGraph n_x (m + 3)).Adj ((1 : Fin (m + 3)), i0) (j0, i0) := by
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj]
      refine Or.inl ⟨?_, rfl⟩
      dsimp [j0]
      rw [SimpleGraph.pathGraph_adj]
      right
      rfl
    rw [Matrix.neumannLaplacian_eqGridLapMatrix, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hneq,
      SimpleGraph.adjMatrix_apply, ite_eq_left hadj]
    norm_num
  have h_right :
      Matrix.neumannLaplacian n_x (m + 3) (j0, i0) (Fin.last (m + 2), i0) = 0 := by
    have hneq : (j0, i0) ≠ (Fin.last (m + 2), i0) := by
      intro hji
      have : (0 : Fin (m + 3)) = Fin.last (m + 2) := congrArg Prod.fst hji
      simp at this
    have hnotadj :
        ¬ (Matrix.gridGraph n_x (m + 3)).Adj (j0, i0) (Fin.last (m + 2), i0) := by
      have hnotadjLast :
          ¬ (SimpleGraph.pathGraph (m + 3)).Adj (0 : Fin (m + 3)) (Fin.last (m + 2)) := by
        rw [SimpleGraph.pathGraph_adj]
        simp [Fin.last]
      intro hadj
      rw [Matrix.gridGraph, SimpleGraph.boxProd_adj] at hadj
      rcases hadj with ⟨hyAdj, _⟩ | ⟨hxAdj, _⟩
      · exact hnotadjLast hyAdj
      · exact hxAdj.ne rfl
    rw [Matrix.neumannLaplacian_eqGridLapMatrix, SimpleGraph.lapMatrix, Matrix.sub_apply,
      SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ hneq,
      SimpleGraph.adjMatrix_apply, ite_eq_right hnotadj]
    norm_num
  have h_neumann :
      Matrix.neumannLaplacian n_x (m + 3) ((1 : Fin (m + 3)), i0) (j0, i0) =
        Matrix.neumannLaplacian n_x (m + 3) (j0, i0) (Fin.last (m + 2), i0) := by
    calc
      Matrix.neumannLaplacian n_x (m + 3) ((1 : Fin (m + 3)), i0) (j0, i0) =
          Matrix.bccb c ((1 : Fin (m + 3)), i0) (j0, i0) := by
            exact congrArg (fun M ↦ M ((1 : Fin (m + 3)), i0) (j0, i0)) h_eq
      _ = Matrix.bccb c (j0, i0) (Fin.last (m + 2), i0) := h_periodic
      _ = Matrix.neumannLaplacian n_x (m + 3) (j0, i0) (Fin.last (m + 2), i0) := by
            exact congrArg (fun M ↦ M (j0, i0) (Fin.last (m + 2), i0)) h_eq |>.symm
  rw [h_left, h_right] at h_neumann
  norm_num at h_neumann

/-- On a rectangular grid with both dimensions positive and at least one greater than
two, the homogeneous Dirichlet Laplacian differs from the BCCB matrix generated by `c`. -/
theorem dirichletGridLaplacian_ne_bccb {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (h_nonperiodic : 2 < n_x ∨ 2 < n_y)
    (c : Matrix (Fin n_x) (Fin n_y) ℝ) :
    Matrix.dirichletGridLaplacian n_x n_y ≠ Matrix.bccb c := by
  rcases h_nonperiodic with h_nonperiodic | h_nonperiodic
  · exact dirichletGridLaplacian_ne_bccb_of_x h_nonperiodic h_y c
  · exact dirichletGridLaplacian_ne_bccb_of_y h_x h_nonperiodic c

/-- On a rectangular grid with both dimensions positive and at least one greater than
two, the homogeneous Dirichlet Laplacian has no BCCB generator. -/
theorem dirichletGridLaplacian_not_bccb {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y)
    (h_nonperiodic : 2 < n_x ∨ 2 < n_y) :
    ¬ ∃ c : Matrix (Fin n_x) (Fin n_y) ℝ,
      Matrix.dirichletGridLaplacian n_x n_y = Matrix.bccb c := by
  intro h_bccb
  rcases h_bccb with ⟨c, hc⟩
  exact dirichletGridLaplacian_ne_bccb h_x h_y h_nonperiodic c hc

/-- On a rectangular grid with both dimensions positive and at least one greater than
two, the homogeneous Neumann Laplacian differs from the BCCB matrix generated by `c`. -/
theorem neumannLaplacian_ne_bccb {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y) (h_nonperiodic : 2 < n_x ∨ 2 < n_y)
    (c : Matrix (Fin n_x) (Fin n_y) ℝ) :
    Matrix.neumannLaplacian n_x n_y ≠ Matrix.bccb c := by
  rcases h_nonperiodic with h_nonperiodic | h_nonperiodic
  · exact neumannLaplacian_ne_bccb_of_x h_nonperiodic h_y c
  · exact neumannLaplacian_ne_bccb_of_y h_x h_nonperiodic c

/-- On a rectangular grid with both dimensions positive and at least one greater than
two, the homogeneous Neumann Laplacian has no BCCB generator. -/
theorem neumannLaplacian_not_bccb {n_x n_y : ℕ}
    (h_x : 0 < n_x) (h_y : 0 < n_y)
    (h_nonperiodic : 2 < n_x ∨ 2 < n_y) :
    ¬ ∃ c : Matrix (Fin n_x) (Fin n_y) ℝ,
      Matrix.neumannLaplacian n_x n_y = Matrix.bccb c := by
  intro h_bccb
  rcases h_bccb with ⟨c, hc⟩
  exact neumannLaplacian_ne_bccb h_x h_y h_nonperiodic c hc


end Matrix
