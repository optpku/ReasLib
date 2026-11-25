module

public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

noncomputable section

open Matrix

variable {ι κ : Type*} [Fintype κ]

/-- The affine feasible set cut out by the linear equations `B x = b`, viewed as the fiber of the
matrix linear map over `b`. -/
def affine_linear_constraint_set (B : Matrix ι κ ℝ) (b : ι → ℝ) : Set (κ → ℝ) :=
  B.mulVecLin ⁻¹' {b}

/-- Membership in `affine_linear_constraint_set B b` means satisfying the linear system
`B x = b`. -/
@[simp] theorem mem_affine_linear_constraint_set (B : Matrix ι κ ℝ) (b : ι → ℝ) (x : κ → ℝ) :
    x ∈ affine_linear_constraint_set B b ↔ B *ᵥ x = b := by
  simp [affine_linear_constraint_set]

/-- The homogeneous constraint set `ker B = {x | B x = 0}`, realized as the kernel of the matrix
linear map. -/
def homogeneous_linear_constraint_set (B : Matrix ι κ ℝ) : Set (κ → ℝ) :=
  LinearMap.ker B.mulVecLin

/-- Membership in `homogeneous_linear_constraint_set B` means solving the homogeneous system
`B x = 0`. -/
@[simp] theorem mem_homogeneous_linear_constraint_set (B : Matrix ι κ ℝ) (x : κ → ℝ) :
    x ∈ homogeneous_linear_constraint_set B ↔ B *ᵥ x = 0 := by
  simp [homogeneous_linear_constraint_set]
