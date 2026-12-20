/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.ActiveSet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

/-!
# Reduced Hessians for active coordinate sets

For an active set of coordinates, let `D_A` and `D_I` be the complementary
diagonal masks on the active and inactive coordinates. The reduced Hessian
`D_I * H * D_I + D_A` keeps the inactive principal block of the original
Hessian, puts the identity on the active block, and zeros the cross terms.
For the nonnegative orthant, the active indices are the vanishing coordinates.
-/

public section

noncomputable section

namespace ActiveSet

universe u

variable {ι : Type u} [DecidableEq ι]

/-- The diagonal matrix `D_A` attached to an active set `A`, with diagonal
entry `1` on active indices and `0` otherwise. -/
@[expose] noncomputable def activeDiagonal (A : Set ι) : Matrix ι ι ℝ :=
  open Classical in
  Matrix.diagonal (fun i ↦ if i ∈ A then 1 else 0)

/-- The `(i,j)` entry of `activeDiagonal A` is `1` on the active diagonal and
`0` elsewhere. -/
theorem activeDiagonal_apply (A : Set ι) (i j : ι) :
    (open Classical in
      activeDiagonal A i j = if i = j then if i ∈ A then 1 else 0 else 0) := by
  classical
  -- Expand the diagonal mask so the entry formula is immediate.
  simp [activeDiagonal, Matrix.diagonal_apply]

/-- The diagonal mask `D_I = 1 - D_A` attached to an active set `A`. -/
@[expose] noncomputable def inactiveDiagonal (A : Set ι) : Matrix ι ι ℝ :=
  1 - activeDiagonal A

/-- The `(i,j)` entry of `inactiveDiagonal A` is `1` on inactive diagonal
coordinates and `0` elsewhere. -/
theorem inactiveDiagonal_apply (A : Set ι) (i j : ι) :
    (open Classical in
      inactiveDiagonal A i j = if i = j then if i ∈ A then 0 else 1 else 0) := by
  classical
  -- Read `D_I = 1 - D_A` entrywise and simplify diagonal and off-diagonal cases.
  rw [inactiveDiagonal, Matrix.sub_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ A
    · simp [activeDiagonal_apply, hi]
    · simp [activeDiagonal_apply, hi]
  · simp [activeDiagonal_apply, hij]

variable [Fintype ι]

/-- The reduced Hessian associated to an active set `A` and an ambient Hessian
matrix `H`, defined by the matrix-mask formula `D_I * H * D_I + D_A`. -/
@[expose] noncomputable def reducedHessian (A : Set ι) (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  inactiveDiagonal A * H * inactiveDiagonal A + activeDiagonal A

/-- An entry of the reduced Hessian is the Kronecker delta when either index is
active and is the ambient Hessian entry when both indices are inactive. -/
theorem reducedHessian_apply (A : Set ι) (H : Matrix ι ι ℝ) (i j : ι) :
    (open Classical in
      reducedHessian A H i j =
        if i ∈ A ∨ j ∈ A then if i = j then 1 else 0 else H i j) := by
  classical
  -- Normalize `D_I` to a literal diagonal matrix before using the diagonal product formulas.
  have hInactive :
      inactiveDiagonal A = Matrix.diagonal (fun k ↦ if k ∈ A then 0 else 1) := by
    apply Matrix.ext
    intro k l
    simp [inactiveDiagonal_apply, Matrix.diagonal_apply]
  -- After rewriting both masks entrywise, the remaining work is a finite case split.
  rw [reducedHessian, hInactive]
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    activeDiagonal_apply]
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> by_cases hij : i = j <;>
    simp [hi, hj, hij]

/-- Rewriting `reducedHessian A H` by its defining mask formula recovers
`D_I * H * D_I + D_A`. -/
theorem reducedHessian_eq (A : Set ι) (H : Matrix ι ι ℝ) :
    reducedHessian A H = inactiveDiagonal A * H * inactiveDiagonal A + activeDiagonal A := by
  -- This is exactly the defining matrix-mask formula.
  rfl

end ActiveSet

namespace NonnegativeOrthant

variable {n : ℕ}

/-- The nonnegative-orthant active mask `D_A(f)` is diagonal, with entry `1`
at each vanishing coordinate of `f` and `0` elsewhere. -/
noncomputable abbrev activeDiagonal
    (f : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ActiveSet.activeDiagonal (ActiveSet.active (fun i x ↦ x i) f)

/-- The `(i,j)` entry of `activeDiagonal f` is `1` exactly on diagonal
coordinates where `f i = 0`. -/
theorem activeDiagonal_apply
    (f : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    activeDiagonal f i j = if i = j then if f i = 0 then 1 else 0 else 0 := by
  -- Specialize the generic active-set formula and rewrite activity as vanishing.
  simpa [activeDiagonal, ActiveSet.mem_active] using
    (ActiveSet.activeDiagonal_apply (A := ActiveSet.active (fun i x ↦ x i) f) i j)

/-- The nonnegative-orthant inactive mask `D_I(f) = 1 - D_A(f)` is diagonal,
with entry `1` at each nonvanishing coordinate of `f` and `0` elsewhere. -/
noncomputable abbrev inactiveDiagonal
    (f : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ActiveSet.inactiveDiagonal (ActiveSet.active (fun i x ↦ x i) f)

/-- The `(i,j)` entry of `inactiveDiagonal f` is `1` exactly on diagonal
coordinates where `f i ≠ 0`, and `0` elsewhere. -/
theorem inactiveDiagonal_apply
    (f : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    inactiveDiagonal f i j = if i = j then if f i = 0 then 0 else 1 else 0 := by
  -- Transport the generic inactive-mask entry formula to the orthant coordinates.
  simpa [inactiveDiagonal, ActiveSet.mem_active] using
    (ActiveSet.inactiveDiagonal_apply (A := ActiveSet.active (fun i x ↦ x i) f) i j)

/-- The nonnegative-orthant reduced Hessian `H_R(f)` for the ambient Hessian
`H` is the active-set reduced Hessian with the vanishing coordinates of `f`
as the active set. -/
noncomputable abbrev reducedHessian
    (f : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ActiveSet.reducedHessian (ActiveSet.active (fun i x ↦ x i) f) H

/-- An entry of the nonnegative-orthant reduced Hessian is the Kronecker
delta `δᵢⱼ` when either coordinate of `f` vanishes, and is the ambient
Hessian entry when both coordinates are nonzero. -/
theorem reducedHessian_apply
    (f : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) :
    reducedHessian f H i j =
      if f i = 0 ∨ f j = 0 then if i = j then 1 else 0 else H i j := by
  -- Specialize the generic reduced-Hessian entry formula and rewrite activity predicates.
  simpa [reducedHessian, ActiveSet.mem_active] using
    (ActiveSet.reducedHessian_apply
      (A := ActiveSet.active (fun i x ↦ x i) f) H i j)

/-- The nonnegative-orthant reduced Hessian is the mask product
`D_I(f) * H * D_I(f) + D_A(f)`. -/
theorem reducedHessian_eq
    (f : EuclideanSpace ℝ (Fin n))
    (H : Matrix (Fin n) (Fin n) ℝ) :
    reducedHessian f H = inactiveDiagonal f * H * inactiveDiagonal f + activeDiagonal f := by
  simpa [reducedHessian, inactiveDiagonal, activeDiagonal] using
    ActiveSet.reducedHessian_eq (ActiveSet.active (fun i x ↦ x i) f) H

end NonnegativeOrthant
