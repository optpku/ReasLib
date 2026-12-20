/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.ConditionNumber
public import ReasLib.LinearAlgebra.Matrix.PosDef.Diagonal
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.WithBot
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regularized Gram matrices

For a real Jacobian `J`, the regularized normal matrix is `Jᵀ * J + μ • D`,
where `D` is the damping matrix. The diagonal Levenberg–Marquardt choice
takes `D` to be the diagonal of `Jᵀ * J`. For this choice, positive
definiteness persists as `μ` increases. On positive damping parameters, the
extended spectral condition number is antitone, with value `⊤` whenever the
matrix fails to be positive definite.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapters 6 and 7.
-/

open Matrix

noncomputable section

@[expose] public section

namespace Matrix

variable {m n : ℕ}

/-- The regularized normal matrix `Jᵀ * J + μ • D` for a real Jacobian `J`, a square
damping matrix `D`, and a real damping parameter `μ`. -/
def regularizedNormal
    (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Jᵀ * J + μ • D

/-- The diagonal damping matrix obtained by retaining the diagonal of the Gram matrix
`Jᵀ * J`. -/
def gramDiagonal (J : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i : Fin n ↦ (Jᵀ * J) i i)

/-- The Levenberg–Marquardt regularized normal matrix with the diagonal of `Jᵀ * J`
as its damping matrix. -/
def diagonallyRegularizedNormal (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  regularizedNormal J (gramDiagonal J) μ

/-- The regularized normal matrix is the sum `Jᵀ * J + μ • D`. -/
@[simp] theorem regularizedNormal_eq
    (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) :
    regularizedNormal J D μ = Jᵀ * J + μ • D :=
  rfl

/-- The Gram diagonal is the diagonal matrix with entries `(Jᵀ * J) i i`. -/
@[simp] theorem gramDiagonal_eq (J : Matrix (Fin m) (Fin n) ℝ) :
    gramDiagonal J = Matrix.diagonal (fun i : Fin n ↦ (Jᵀ * J) i i) :=
  rfl

/-- The Gram diagonal agrees with `Jᵀ * J` at each diagonal entry. -/
@[simp] theorem gramDiagonal_apply_diag (J : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
    gramDiagonal J i i = (Jᵀ * J) i i := by
  simp [gramDiagonal_eq]

/-- The Gram diagonal vanishes at distinct row and column indices. -/
@[simp] theorem gramDiagonal_apply_offDiag
    (J : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    gramDiagonal J i j = 0 := by
  simp [gramDiagonal_eq, hij]

/-- Diagonal regularization adds `μ` times the Gram diagonal to `Jᵀ * J`. -/
@[simp] theorem diagonallyRegularizedNormal_eq (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    diagonallyRegularizedNormal J μ = Jᵀ * J + μ • gramDiagonal J :=
  rfl

/-- The regularized normal matrix with strictly positive diagonal damping `D` is
positive definite for every `μ > 0`. -/
theorem regularizedNormal_posDef
    (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : IsPositiveDefiniteDiagonalMatrix D) {μ : ℝ} (hμ : 0 < μ) :
    (regularizedNormal J D μ).PosDef := by
  have hGram : (Jᵀ * J).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self J
  have hScaled : (μ • D).PosDef := hD.posDef.smul hμ
  exact Matrix.PosDef.posSemidef_add hGram hScaled

/-- The regularized normal matrix with strictly positive diagonal damping `D` is
Hermitian for each parameter in `Set.Ioi (0 : ℝ)`. -/
theorem regularizedNormal_isHermitian
    (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : IsPositiveDefiniteDiagonalMatrix D) (μ : Set.Ioi (0 : ℝ)) :
    (regularizedNormal J D μ.1).IsHermitian := by
  have hGram : (Jᵀ * J).IsHermitian := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self J
  exact hGram.add (hD.isHermitian.smul (IsSelfAdjoint.all μ.1))

/-- The spectral condition number of `Jᵀ * J + μ • D` for a positive-definite diagonal
damping matrix `D` and a damping parameter in `Set.Ioi (0 : ℝ)`. -/
def regularizedNormalConditionNumber
    (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : IsPositiveDefiniteDiagonalMatrix D) (hn : 0 < n) (μ : Set.Ioi (0 : ℝ)) : ℝ :=
  hermitianSpectralConditionNumber (regularizedNormal_isHermitian J D hD μ) hn

/-- The spectral condition number of `Jᵀ * J + μ • gramDiagonal J` at a positive damping
parameter `μ`, assuming positive definiteness for every parameter in `Set.Ioi (0 : ℝ)`. -/
def diagonallyRegularizedNormalConditionNumber
    (J : Matrix (Fin m) (Fin n) ℝ)
    (hPos : ∀ μ : Set.Ioi (0 : ℝ), (diagonallyRegularizedNormal J μ.1).PosDef)
    (hn : 0 < n) (μ : Set.Ioi (0 : ℝ)) : ℝ :=
  posDefSpectralConditionNumber (hPos μ) hn

/-- The diagonal matrix formed from the diagonal entries of the Gram matrix
`Jᵀ * J` is positive semidefinite. -/
theorem gramDiagonal_posSemidef
    (J : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.gramDiagonal J).PosSemidef := by
  -- The Gram matrix `Jᵀ * J` is positive semidefinite, so its diagonal entries are nonnegative.
  have hDiag :
      0 ≤ fun i : Fin n ↦ (Jᵀ * J) i i := by
    intro i
    change (0 : ℝ) ≤ (Jᵀ * J) i i
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self J).diag_nonneg (i := i)
  -- A diagonal matrix with nonnegative diagonal is positive semidefinite.
  simpa [Matrix.gramDiagonal] using Matrix.PosSemidef.diagonal hDiag

/-- Each diagonal entry of the regularized normal matrix is `1 + μ` times
the corresponding Gram diagonal entry. -/
theorem diagonallyRegularizedNormal_apply_diag
    (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) (i : Fin n) :
    (Matrix.diagonallyRegularizedNormal J μ) i i =
      (1 + μ) * (Matrix.gramDiagonal J) i i := by
  -- On the diagonal, both `Jᵀ * J` and the source damping matrix contribute the same entry.
  simp only [diagonallyRegularizedNormal_eq, add_apply, smul_apply, smul_eq_mul,
    gramDiagonal_apply_diag]
  ring

/-- For every real damping parameter, the diagonally regularized normal matrix is Hermitian. -/
theorem diagonallyRegularizedNormal_isHermitian
    (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ) :
    (Matrix.diagonallyRegularizedNormal J μ).IsHermitian := by
  rw [diagonallyRegularizedNormal_eq, gramDiagonal_eq]
  have hGram : (Jᵀ * J).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self J
  exact hGram.add ((Matrix.isHermitian_diagonal _).smul (IsSelfAdjoint.all μ))

/-- Changing the damping parameter adds the parameter difference times the Gram diagonal. -/
theorem diagonallyRegularizedNormal_eq_add_damping
    (J : Matrix (Fin m) (Fin n) ℝ) (μ₁ μ₂ : ℝ) :
    Matrix.diagonallyRegularizedNormal J μ₂ =
      Matrix.diagonallyRegularizedNormal J μ₁ +
        (μ₂ - μ₁) • Matrix.gramDiagonal J := by
  rw [diagonallyRegularizedNormal_eq J μ₂, diagonallyRegularizedNormal_eq J μ₁,
    add_assoc, ← add_smul, add_comm μ₁ (μ₂ - μ₁), sub_add_cancel]

/-- Positive definiteness of the diagonally regularized normal matrix persists
when the real damping parameter increases. -/
theorem diagonallyRegularizedNormal_posDef_of_le
    (J : Matrix (Fin m) (Fin n) ℝ) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂)
    (hPos : (Matrix.diagonallyRegularizedNormal J μ₁).PosDef) :
    (Matrix.diagonallyRegularizedNormal J μ₂).PosDef := by
  have hδ : 0 ≤ μ₂ - μ₁ := sub_nonneg.mpr hμ
  have hPert :
      ((μ₂ - μ₁) • Matrix.gramDiagonal J).PosSemidef := by
    simpa using (gramDiagonal_posSemidef J).smul hδ
  -- Rewrite the larger matrix as the smaller one plus a PSD perturbation.
  rw [diagonallyRegularizedNormal_eq_add_damping J μ₁ μ₂]
  exact Matrix.PosDef.add_posSemidef hPos hPert

/-- The extended spectral condition number of the diagonally regularized normal matrix at
a positive damping parameter equals the ordinary spectral condition number if the matrix
is positive definite and is `⊤` otherwise. -/
def diagonallyRegularizedNormalExtendedConditionNumber
    (J : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (μ : Set.Ioi (0 : ℝ)) : WithTop ℝ := by
  classical
  exact
    if hμ : (Matrix.diagonallyRegularizedNormal J μ.1).PosDef then
      posDefSpectralConditionNumber hμ hn
    else
      ⊤

/-- At a positive damping parameter with positive-definite regularized normal matrix,
the extended condition number is the ordinary spectral condition number. -/
theorem diagonallyRegularizedNormalExtendedConditionNumber_of_posDef
    (J : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (μ : Set.Ioi (0 : ℝ))
    (hμ : (diagonallyRegularizedNormal J μ.1).PosDef) :
    diagonallyRegularizedNormalExtendedConditionNumber J hn μ =
      (posDefSpectralConditionNumber hμ hn : WithTop ℝ) := by
  rw [diagonallyRegularizedNormalExtendedConditionNumber, dite_eq_left hμ]

/-- At a positive damping parameter where the regularized normal matrix fails to be
positive definite, the extended condition number is `⊤`. -/
theorem diagonallyRegularizedNormalExtendedConditionNumber_of_not_posDef
    (J : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (μ : Set.Ioi (0 : ℝ))
    (hμ : ¬ (diagonallyRegularizedNormal J μ.1).PosDef) :
    diagonallyRegularizedNormalExtendedConditionNumber J hn μ = ⊤ := by
  rw [diagonallyRegularizedNormalExtendedConditionNumber, dite_eq_right hμ]

/-- Evaluating the quadratic form on a unit eigenvector gives its eigenvalue. -/
private theorem eigenvectorInner_eq_eigenvalue
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (i : Fin n) :
    inner ℝ (A.toEuclideanLin (hA.eigenvectorBasis i)) (hA.eigenvectorBasis i) =
      hA.eigenvalues i := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa using (hA.eigenvalues_eq i).symm

/-- If the regularized normal matrix is positive definite and `1 + μ > 0`, its ordered
eigenvalues divided by `1 + μ` bound the Gram-diagonal quadratic form on unit vectors,
and scale by the squared norm on arbitrary vectors. -/
private theorem gramDiagonal_quadratic_bounds
    (J : Matrix (Fin m) (Fin n) ℝ) {μ : ℝ}
    (hM : (Matrix.diagonallyRegularizedNormal J μ).PosDef)
    (hn : 0 < n) (hOne : 0 < 1 + μ)
    (u : EuclideanSpace ℝ (Fin n)) :
    smallestHermitianEigenvalue hM.1 hn / (1 + μ) * ‖u‖ ^ 2 ≤
        inner ℝ ((Matrix.gramDiagonal J).toEuclideanLin u) u ∧
      inner ℝ ((Matrix.gramDiagonal J).toEuclideanLin u) u ≤
        largestHermitianEigenvalue hM.1 hn / (1 + μ) * ‖u‖ ^ 2 := by
  have hEntryBounds :
      ∀ i : Fin n,
        smallestHermitianEigenvalue hM.1 hn / (1 + μ) ≤ (Jᵀ * J) i i ∧
          (Jᵀ * J) i i ≤ largestHermitianEigenvalue hM.1 hn / (1 + μ) := by
    intro i
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ i
    have he_ne : e ≠ 0 := by
      -- A standard basis vector is nonzero.
      dsimp [e]
      exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.ne_zero i
    have hLowerRay :=
      (IsHermitian.rayleigh_mem_Icc_endpoints hM.1 hn e he_ne).1
    have hUpperRay :=
      (IsHermitian.rayleigh_mem_Icc_endpoints hM.1 hn e he_ne).2
    have hDiag :
        inner ℝ ((Matrix.diagonallyRegularizedNormal J μ).toEuclideanLin e) e =
          (1 + μ) * (Jᵀ * J) i i := by
      -- On a basis vector, the regularized quadratic form collapses to the corresponding diagonal.
      simpa only [e, inner_toEuclideanLin_basisFun_eq_diag, gramDiagonal_apply_diag] using
        diagonallyRegularizedNormal_apply_diag J μ i
    have hLowerScaled :
        smallestHermitianEigenvalue hM.1 hn ≤ (1 + μ) * (Jᵀ * J) i i := by
      -- The least eigenvalue bounds every basis-vector Rayleigh quotient from below.
      have hNormE : ‖e‖ ^ 2 = 1 := by
        simp [e]
      rw [hDiag, hNormE, div_one] at hLowerRay
      exact hLowerRay
    have hUpperScaled :
        (1 + μ) * (Jᵀ * J) i i ≤ largestHermitianEigenvalue hM.1 hn := by
      -- The greatest eigenvalue bounds every basis-vector Rayleigh quotient from above.
      have hNormE : ‖e‖ ^ 2 = 1 := by
        simp [e]
      rw [hDiag, hNormE, div_one] at hUpperRay
      exact hUpperRay
    constructor
    · -- Divide the lower basis-vector bound by the positive factor `1 + μ`.
      exact (div_le_iff₀ hOne).2 (by simpa [mul_comm] using hLowerScaled)
    · -- Divide the upper basis-vector bound by the same positive factor.
      exact (le_div_iff₀ hOne).2 (by simpa [mul_comm] using hUpperScaled)
  -- Upgrade the coordinate bounds on the diagonal entries to the full quadratic form.
  simpa [Matrix.gramDiagonal] using
    inner_toEuclideanLin_diagonal_bounds
      (d := fun i : Fin n ↦ (Jᵀ * J) i i)
      (smallestHermitianEigenvalue hM.1 hn / (1 + μ))
      (largestHermitianEigenvalue hM.1 hn / (1 + μ))
      hEntryBounds u

/-- Changing the damping parameter adds the parameter difference times the
Gram-diagonal quadratic form to the regularized quadratic form. -/
private theorem regularizedQuadratic_eq_add_damping
    (J : Matrix (Fin m) (Fin n) ℝ) (μ₁ μ₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((Matrix.diagonallyRegularizedNormal J μ₂).toEuclideanLin u) u =
      inner ℝ ((Matrix.diagonallyRegularizedNormal J μ₁).toEuclideanLin u) u +
        (μ₂ - μ₁) * inner ℝ ((Matrix.gramDiagonal J).toEuclideanLin u) u := by
  -- Rewrite the larger matrix as the smaller one plus the extra damping, then expand linearity of
  -- the quadratic form once.
  rw [diagonallyRegularizedNormal_eq_add_damping J μ₁ μ₂]
  simp only [toEuclideanLin, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_left, real_inner_smul_left]

/-- If the regularized normal matrix at a positive parameter `μ₁` is positive definite
and `μ₁ ≤ μ₂`, then the largest eigenvalue at `μ₂` is at most its value at `μ₁` scaled
by `(1 + μ₂) / (1 + μ₁)`, and the smallest eigenvalue is at least its value scaled by
the same factor. -/
theorem diagonallyRegularizedNormal_endpointScaleBounds_of_le
    (J : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    {μ₁ μ₂ : Set.Ioi (0 : ℝ)} (hμ : μ₁ ≤ μ₂)
    (hPos₁ : (Matrix.diagonallyRegularizedNormal J μ₁.1).PosDef) :
    let hPos₂ := diagonallyRegularizedNormal_posDef_of_le J hμ hPos₁
    let c : ℝ := (1 + μ₂.1) / (1 + μ₁.1)
    largestHermitianEigenvalue hPos₂.1 hn ≤ c * largestHermitianEigenvalue hPos₁.1 hn ∧
      c * smallestHermitianEigenvalue hPos₁.1 hn ≤ smallestHermitianEigenvalue hPos₂.1 hn := by
  let hPos₂ := diagonallyRegularizedNormal_posDef_of_le J hμ hPos₁
  let δ : ℝ := μ₂.1 - μ₁.1
  let c : ℝ := (1 + μ₂.1) / (1 + μ₁.1)
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
  let iTop : Fin n := e ⟨0, by simpa using hn⟩
  let iBot : Fin n :=
    e ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩
  let uTop : EuclideanSpace ℝ (Fin n) := hPos₂.1.eigenvectorBasis iTop
  let uBot : EuclideanSpace ℝ (Fin n) := hPos₂.1.eigenvectorBasis iBot
  have hδ : 0 ≤ δ := by
    exact sub_nonneg.mpr hμ
  have hOne₁ : 0 < 1 + μ₁.1 := by
    have hμ₁ : (0 : ℝ) < μ₁.1 := μ₁.2
    nlinarith
  have hNormTop : ‖uTop‖ ^ 2 = 1 := by
    -- The extremal eigenvectors come from an orthonormal basis, hence have unit norm.
    have hNorm : ‖uTop‖ = 1 := by
      dsimp [uTop]
      exact hPos₂.1.eigenvectorBasis.norm_eq_one iTop
    nlinarith [hNorm]
  have hNormBot : ‖uBot‖ ^ 2 = 1 := by
    -- The same unit-norm fact holds for the bottom eigenvector.
    have hNorm : ‖uBot‖ = 1 := by
      dsimp [uBot]
      exact hPos₂.1.eigenvectorBasis.norm_eq_one iBot
    nlinarith [hNorm]
  have huTop_ne : uTop ≠ 0 := by
    -- Orthonormal basis vectors are nonzero.
    simpa [uTop] using hPos₂.1.eigenvectorBasis.orthonormal.ne_zero iTop
  have huBot_ne : uBot ≠ 0 := by
    -- The bottom eigenvector is also nonzero for the same reason.
    simpa [uBot] using hPos₂.1.eigenvectorBasis.orthonormal.ne_zero iBot
  have hTopEq :
      inner ℝ
          ((Matrix.diagonallyRegularizedNormal J μ₂.1).toEuclideanLin uTop) uTop =
        largestHermitianEigenvalue hPos₂.1 hn := by
    -- Evaluate the larger matrix on its top eigenvector and rewrite to the ordered endpoint.
    calc
      inner ℝ
          ((Matrix.diagonallyRegularizedNormal J μ₂.1).toEuclideanLin uTop) uTop =
        hPos₂.1.eigenvalues iTop := by
          simpa [uTop] using eigenvectorInner_eq_eigenvalue hPos₂.1 iTop
      _ = largestHermitianEigenvalue hPos₂.1 hn := by
          simpa [iTop] using largestHermitianEigenvalue_eq_publicEigenvalue hPos₂.1 hn
  have hBotEq :
      inner ℝ
          ((Matrix.diagonallyRegularizedNormal J μ₂.1).toEuclideanLin uBot) uBot =
        smallestHermitianEigenvalue hPos₂.1 hn := by
    -- Evaluate the larger matrix on its bottom eigenvector.
    calc
      inner ℝ
          ((Matrix.diagonallyRegularizedNormal J μ₂.1).toEuclideanLin uBot) uBot =
        hPos₂.1.eigenvalues iBot := by
          simpa [uBot] using eigenvectorInner_eq_eigenvalue hPos₂.1 iBot
      _ = smallestHermitianEigenvalue hPos₂.1 hn := by
          simpa [iBot] using smallestHermitianEigenvalue_eq_publicEigenvalue hPos₂.1 hn
  have hRayTop :
      inner ℝ
          ((Matrix.diagonallyRegularizedNormal J μ₁.1).toEuclideanLin uTop) uTop ≤
        largestHermitianEigenvalue hPos₁.1 hn := by
    -- Evaluate the smaller matrix Rayleigh quotient on the larger matrix's top eigenvector.
    have hTop := (IsHermitian.rayleigh_mem_Icc_endpoints hPos₁.1 hn uTop huTop_ne).2
    rw [hNormTop, div_one] at hTop
    exact hTop
  have hRayBot :
      smallestHermitianEigenvalue hPos₁.1 hn ≤
        inner ℝ
          ((Matrix.diagonallyRegularizedNormal J μ₁.1).toEuclideanLin uBot) uBot := by
    -- The smaller matrix's bottom endpoint also bounds the larger matrix's bottom eigenvector.
    have hBot := (IsHermitian.rayleigh_mem_Icc_endpoints hPos₁.1 hn uBot huBot_ne).1
    rw [hNormBot, div_one] at hBot
    exact hBot
  have hDTop :
      inner ℝ ((Matrix.gramDiagonal J).toEuclideanLin uTop) uTop ≤
        largestHermitianEigenvalue hPos₁.1 hn / (1 + μ₁.1) := by
    -- Apply the Gram-diagonal quadratic bound to the top eigenvector and use its unit norm.
    have hTop :=
      (gramDiagonal_quadratic_bounds J hPos₁ hn hOne₁ uTop).2
    simpa [hNormTop] using hTop
  have hDBot :
      smallestHermitianEigenvalue hPos₁.1 hn / (1 + μ₁.1) ≤
        inner ℝ ((Matrix.gramDiagonal J).toEuclideanLin uBot) uBot := by
    -- The same damping bound supplies the lower endpoint control on the bottom eigenvector.
    have hBot :=
      (gramDiagonal_quadratic_bounds J hPos₁ hn hOne₁ uBot).1
    simpa [hNormBot] using hBot
  have hScaleTop :
      largestHermitianEigenvalue hPos₂.1 hn ≤
        largestHermitianEigenvalue hPos₁.1 hn +
          δ * (largestHermitianEigenvalue hPos₁.1 hn / (1 + μ₁.1)) := by
    -- Split the larger quadratic form into the old quadratic form plus the damping perturbation.
    rw [← hTopEq, regularizedQuadratic_eq_add_damping]
    exact add_le_add hRayTop (mul_le_mul_of_nonneg_left hDTop hδ)
  have hScaleBot :
      smallestHermitianEigenvalue hPos₁.1 hn +
          δ * (smallestHermitianEigenvalue hPos₁.1 hn / (1 + μ₁.1)) ≤
        smallestHermitianEigenvalue hPos₂.1 hn := by
    -- The lower endpoint gains the same nonnegative damping contribution.
    rw [← hBotEq, regularizedQuadratic_eq_add_damping]
    exact add_le_add hRayBot (mul_le_mul_of_nonneg_left hDBot hδ)
  have hTopRewrite :
      largestHermitianEigenvalue hPos₁.1 hn +
          δ * (largestHermitianEigenvalue hPos₁.1 hn / (1 + μ₁.1)) =
        c * largestHermitianEigenvalue hPos₁.1 hn := by
    -- Convert the additive scaling factor to the common ratio `(1 + μ₂) / (1 + μ₁)`.
    unfold c δ
    field_simp [ne_of_gt hOne₁]
    ring_nf
  have hBotRewrite :
      smallestHermitianEigenvalue hPos₁.1 hn +
          δ * (smallestHermitianEigenvalue hPos₁.1 hn / (1 + μ₁.1)) =
        c * smallestHermitianEigenvalue hPos₁.1 hn := by
    -- The same scalar identity rewrites the lower endpoint scaling factor.
    unfold c δ
    field_simp [ne_of_gt hOne₁]
    ring_nf
  constructor
  · -- Rewrite the additive upper bound into the common multiplicative scale factor.
    rw [← hTopRewrite]
    exact hScaleTop
  · -- Rewrite the additive lower bound into the same common scale factor.
    rw [← hBotRewrite]
    exact hScaleBot

/-- An upper bound on the numerator and a lower bound on the denominator by a common
multiplicative factor give an upper bound on their ratio, provided the reference numerator
is nonnegative and both denominators are positive. -/
private theorem ratio_le_ratio_of_commonScale
    {a₁ a₂ b₁ b₂ c : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (ha : a₂ ≤ c * a₁) (hb : c * b₁ ≤ b₂) :
    a₂ / b₂ ≤ a₁ / b₁ := by
  have hb₁_nonneg : 0 ≤ b₁ := le_of_lt hb₁
  -- Clear the positive denominators and compare the cross products using the shared scale factor.
  refine (div_le_div_iff₀ hb₂ hb₁).2 ?_
  have hLeft : a₂ * b₁ ≤ (c * a₁) * b₁ := by
    exact mul_le_mul_of_nonneg_right ha hb₁_nonneg
  have hRight : (c * a₁) * b₁ ≤ a₁ * b₂ := by
    have hScaled := mul_le_mul_of_nonneg_left hb ha₁
    simpa [mul_assoc, mul_left_comm, mul_comm] using hScaled
  exact le_trans hLeft hRight

/-- The extended spectral condition number of a diagonally regularized normal matrix
is antitone on the positive damping parameters. -/
theorem diagonallyRegularizedNormalExtendedConditionNumber_antitone
    (J : Matrix (Fin m) (Fin n) ℝ)
    (hn : 0 < n) :
    Antitone
      (diagonallyRegularizedNormalExtendedConditionNumber J hn) := by
  intro μ₁ μ₂ hμ
  by_cases hPos₁ :
      (Matrix.diagonallyRegularizedNormal J μ₁.1).PosDef
  · have hPos₂ :
        (Matrix.diagonallyRegularizedNormal J μ₂.1).PosDef :=
      diagonallyRegularizedNormal_posDef_of_le J hμ hPos₁
    have hSmall₁ :
        0 < smallestHermitianEigenvalue hPos₁.1 hn :=
      PosDef.smallestHermitianEigenvalue_pos hPos₁ hn
    have hSmall₂ :
        0 < smallestHermitianEigenvalue hPos₂.1 hn :=
      PosDef.smallestHermitianEigenvalue_pos hPos₂ hn
    have hLarge₁ :
        0 ≤ largestHermitianEigenvalue hPos₁.1 hn := by
      exact le_of_lt (PosDef.largestHermitianEigenvalue_pos hPos₁ hn)
    have hScale :=
      diagonallyRegularizedNormal_endpointScaleBounds_of_le J hn hμ hPos₁
    have hRatio :
        posDefSpectralConditionNumber hPos₂ hn ≤ posDefSpectralConditionNumber hPos₁ hn := by
      -- The endpoint scaling bounds have the same positive factor, so the ratio decreases.
      simpa [posDefSpectralConditionNumber_eq, hermitianSpectralConditionNumber_eq] using
        ratio_le_ratio_of_commonScale hLarge₁ hSmall₁ hSmall₂ hScale.1 hScale.2
    rw [diagonallyRegularizedNormalExtendedConditionNumber_of_posDef J hn μ₂ hPos₂,
      diagonallyRegularizedNormalExtendedConditionNumber_of_posDef J hn μ₁ hPos₁]
    exact WithTop.coe_le_coe.mpr hRatio
  · rw [diagonallyRegularizedNormalExtendedConditionNumber_of_not_posDef J hn μ₁ hPos₁]
    exact le_top

end Matrix
