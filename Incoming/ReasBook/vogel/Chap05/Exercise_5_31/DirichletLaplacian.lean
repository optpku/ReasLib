/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Combinatorics.SimpleGraph.GridLaplacian

/-!
# Dirichlet discrete Laplacian on a rectangular grid

The five-point stencil for the negative discrete Laplacian with homogeneous Dirichlet
boundary conditions gives an HTTB (block Toeplitz with Toeplitz blocks) matrix. It equals
the interior grid graph Laplacian plus a diagonal correction of four minus the vertex degree.
-/

/- vogel | Chap05.Exercise_5_31 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Exercise_5_31.DirichletLaplacian
The Dirichlet discrete Laplacian is positive definite for all grid dimensions, including
empty grids, where there is no nonzero test vector. -/
#check (_root_.Matrix.dirichletGridLaplacian_posDef :
  ∀ (n_x n_y : ℕ), Matrix.PosDef (Matrix.dirichletGridLaplacian n_x n_y))

/- The five-point stencil is 4 at the center, -1 at each axial unit offset, and 0 elsewhere. -/
#check (_root_.Matrix.dirichletGridLaplacianKernel : ℤ → ℤ → ℝ)

/- The homogeneous Dirichlet operator is realized as an HTTB matrix on the
`n_y × n_x` interior grid, with the row coordinate first. -/
#check (_root_.Matrix.dirichletGridLaplacian :
  ∀ (n_x n_y : ℕ), Matrix (Fin n_y × Fin n_x) (Fin n_y × Fin n_x) ℝ)

/- Each matrix entry evaluates the stencil at the signed column and row offsets, in that order. -/
#check (_root_.Matrix.dirichletGridLaplacian_apply :
  ∀ (n_x n_y : ℕ) (j l : Fin n_y) (i k : Fin n_x),
    Matrix.dirichletGridLaplacian n_x n_y (j, i) (l, k) =
      Matrix.dirichletGridLaplacianKernel
        (((i : ℕ) : ℤ) - ((k : ℕ) : ℤ))
        (((j : ℕ) : ℤ) - ((l : ℕ) : ℤ)))

/- Every diagonal entry of the stencil matrix is 4. -/
#check (_root_.Matrix.dirichletGridLaplacian_apply_self :
  ∀ (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x),
    Matrix.dirichletGridLaplacian n_x n_y ji ji = 4)

/- The boundary-correction weight is four minus the interior grid vertex degree. -/
#check (_root_.Matrix.dirichletGridBoundaryWeight :
  ∀ (n_x n_y : ℕ), Fin n_y × Fin n_x → ℝ)

/- Every vertex of a finite path graph has degree at most two. -/
#check (_root_.SimpleGraph.degree_pathGraph_le_two :
  ∀ (n : ℕ) (v : Fin n), (SimpleGraph.pathGraph n).degree v ≤ 2)

/- The initial vertex of a nonempty finite path graph has at most one neighbor. -/
#check (_root_.SimpleGraph.degree_pathGraph_zero_le_one :
  ∀ {n : ℕ} (hn : 0 < n), (SimpleGraph.pathGraph n).degree ⟨0, hn⟩ ≤ 1)

/- Between distinct grid vertices, the entry is -1 on adjacencies and 0 otherwise. -/
#check (_root_.Matrix.dirichletGridLaplacian_apply_offDiag :
  ∀ (n_x n_y : ℕ) (j l : Fin n_y) (i k : Fin n_x) (hneq : (j, i) ≠ (l, k)),
    Matrix.dirichletGridLaplacian n_x n_y (j, i) (l, k) =
      if (Matrix.gridGraph n_x n_y).Adj (j, i) (l, k) then -1 else 0)

/- In row and column coordinates, the boundary weight is four minus the grid-graph degree. -/
#check (_root_.Matrix.dirichletGridBoundaryWeight_apply :
  ∀ (n_x n_y : ℕ) (j : Fin n_y) (i : Fin n_x),
    Matrix.dirichletGridBoundaryWeight n_x n_y (j, i) =
      4 - ((Matrix.gridGraph n_x n_y).degree (j, i) : ℝ))

/- The stencil matrix is the product-grid graph Laplacian plus the diagonal boundary correction.
At each interior vertex the correction contributes four minus its degree, so the two diagonal
contributions sum to four. -/
#check (_root_.Matrix.dirichletGridLaplacian_eq_lapMatrix_add_diagonal :
  ∀ (n_x n_y : ℕ),
    Matrix.dirichletGridLaplacian n_x n_y =
      (Matrix.gridGraph n_x n_y).lapMatrix ℝ +
        Matrix.diagonal (Matrix.dirichletGridBoundaryWeight n_x n_y))

/- Every boundary-correction weight is nonnegative. -/
#check (_root_.Matrix.dirichletGridBoundaryWeight_nonneg :
  ∀ (n_x n_y : ℕ) (ji : Fin n_y × Fin n_x),
    0 ≤ Matrix.dirichletGridBoundaryWeight n_x n_y ji)

/- The boundary-correction weight is strictly positive at the origin when both side lengths
are positive. -/
#check (_root_.Matrix.dirichletGridBoundaryWeight_pos_origin :
  ∀ {n_x n_y : ℕ} (hx : 0 < n_x) (hy : 0 < n_y),
    let origin : Fin n_y × Fin n_x := (⟨0, hy⟩, ⟨0, hx⟩)
    0 < Matrix.dirichletGridBoundaryWeight n_x n_y origin)

/- The Dirichlet discrete Laplacian is symmetric. -/
#check (_root_.Matrix.dirichletGridLaplacian_isSymm :
  ∀ (n_x n_y : ℕ), Matrix.IsSymm (Matrix.dirichletGridLaplacian n_x n_y))

/- The Dirichlet discrete Laplacian is positive semidefinite. -/
#check (_root_.Matrix.dirichletGridLaplacian_posSemidef :
  ∀ (n_x n_y : ℕ), Matrix.PosSemidef (Matrix.dirichletGridLaplacian n_x n_y))
