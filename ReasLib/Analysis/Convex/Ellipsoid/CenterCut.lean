/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Ellipsoid
import ReasLib.Analysis.Matrix.EuclideanAction
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Center cuts of ellipsoids

A center cut intersects an ellipsoid with a half-space whose boundary passes
through its center. In dimension at least two, a nonzero cutting direction
gives an enclosing ellipsoid by shifting the center and applying a scaled
rank-one update to the positive-definite shape matrix.

The updated matrix remains positive definite, and the new ellipsoid's volume
is bounded by the original volume times `(1 - 1 / (n + 1)^2)^(n / 2)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

noncomputable section

open MeasureTheory Matrix
open scoped RealInnerProductSpace MatrixOrder EllipsoidNotation

variable {n : ℕ}

/-- The half-ellipsoid cut `E₊` obtained by intersecting `E(H, x̄)` with the halfspace
`⟪g, x - x̄⟫ ≤ 0`. -/
@[expose] def centerCutEllipsoid (H : Matrix (Fin n) (Fin n) ℝ) (xBar g : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x ∈ E(H, xBar) ∧ inner ℝ g (x - xBar) ≤ 0}

namespace EllipsoidNotation

scoped notation:max "E₊(" H ", " xBar ", " g ")" => centerCutEllipsoid H xBar g

end EllipsoidNotation

/-- Membership in `E₊` is ellipsoid membership together with the cutting inequality. -/
theorem mem_centerCutEllipsoid_iff {H : Matrix (Fin n) (Fin n) ℝ} {xBar g x : EuclideanSpace ℝ (Fin n)} :
    x ∈ E₊(H, xBar, g) ↔
      x ∈ E(H, xBar) ∧ inner ℝ g (x - xBar) ≤ 0 :=
  Iff.rfl

/-- A point belongs to the center-cut ellipsoid exactly when the inverse quadratic form of
`x - xBar` is at most one and the inner product of `g` with `xBar - x` is nonnegative. -/
theorem mem_centerCutEllipsoid_iff_quadratic
    {H : Matrix (Fin n) (Fin n) ℝ} {xBar g x : EuclideanSpace ℝ (Fin n)} :
    x ∈ E₊(H, xBar, g) ↔
      inner ℝ ((H⁻¹).toEuclideanLin (x - xBar)) (x - xBar) ≤ 1 ∧
        0 ≤ inner ℝ g (xBar - x) := by
  rw [mem_centerCutEllipsoid_iff, mem_affineEllipsoid_iff]
  constructor
  · rintro ⟨hxEll, hxCut⟩
    refine ⟨hxEll, ?_⟩
    simpa only [inner_sub_right, sub_nonneg, sub_nonpos] using hxCut
  · rintro ⟨hxEll, hxCut⟩
    refine ⟨hxEll, ?_⟩
    simpa only [inner_sub_right, sub_nonneg, sub_nonpos] using hxCut

/-- The bilinear form attached to a matrix acts by the associated
Euclidean quadratic form. -/
private def matrixBilin (A : Matrix (Fin n) (Fin n) ℝ) : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) :=
  ((innerSL ℝ).comp A.toEuclideanLin.toContinuousLinearMap).toBilinForm

/-- A positive-definite matrix induces a symmetric bilinear form. -/
private theorem matrixBilin_isSymm_of_posDef
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) :
    LinearMap.IsSymm (matrixBilin A) := by
  -- Positive operators are symmetric, so the induced bilinear form is symmetric as well.
  rw [← LinearMap.BilinForm.isSymm_iff, LinearMap.BilinForm.isSymm_def]
  intro x y
  change inner ℝ (A.toEuclideanLin x) y = inner ℝ (A.toEuclideanLin y) x
  have hPosLin : A.toEuclideanLin.IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hA.posSemidef
  simpa [real_inner_comm] using hPosLin.isSymmetric x y

/-- The quadratic form of a positive-definite matrix is nonnegative. -/
private theorem matrixBilin_nonneg_of_posDef
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ matrixBilin A x x := by
  -- This is the usual nonnegativity of the quadratic form attached to a positive operator.
  change 0 ≤ inner ℝ (A.toEuclideanLin x) x
  have hPosLin : A.toEuclideanLin.IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hA.posSemidef
  simpa [real_inner_comm] using hPosLin.inner_nonneg_right x

/-- The inverse matrix cancels the original matrix on Euclidean vectors. -/
private theorem nonsing_inv_toEuclideanLin_comp
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    (H⁻¹).toEuclideanLin (H.toEuclideanLin x) = x := by
  -- Convert the Euclidean action back to matrix `mulVec` and cancel with the nonsingular inverse.
  have hHdet : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  have hmul : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHdet
  rw [Matrix.toEuclideanLin_mul_apply, hmul]
  simp

/-- The `H⁻¹` quadratic form controls the cut pairing by weighted
Cauchy-Schwarz. -/
private theorem cut_pairing_sq_le
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (g y : EuclideanSpace ℝ (Fin n)) :
    (inner ℝ g y) ^ (2 : ℕ) ≤
      inner ℝ (H.toEuclideanLin g) g *
        inner ℝ ((H⁻¹).toEuclideanLin y) y := by
  let B : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin n)) := matrixBilin H⁻¹
  have hB_nonneg : ∀ z : EuclideanSpace ℝ (Fin n), 0 ≤ B z z := by
    intro z
    simpa [B] using matrixBilin_nonneg_of_posDef H⁻¹ hH.inv z
  have hB_symm : LinearMap.IsSymm B := by
    simpa [B] using matrixBilin_isSymm_of_posDef H⁻¹ hH.inv
  have hB_symm_form : B.IsSymm := (LinearMap.BilinForm.isSymm_iff).2 hB_symm
  have hcs : B y (H.toEuclideanLin g) ^ 2 ≤ B y y * B (H.toEuclideanLin g) (H.toEuclideanLin g) := by
    first
    | exact LinearMap.BilinForm.apply_sq_le_of_symm B hB_nonneg hB_symm_form y (H.toEuclideanLin g)
    | exact LinearMap.BilinForm.apply_sq_le_of_symm B hB_nonneg hB_symm y (H.toEuclideanLin g)
  have hleft :
      B y (H.toEuclideanLin g) = inner ℝ g y := by
    -- Symmetry lets us move the `H⁻¹` action onto `H g`, where it cancels.
    calc
      B y (H.toEuclideanLin g) = B (H.toEuclideanLin g) y := by
        exact hB_symm_form.eq _ _
      _ = inner ℝ ((H⁻¹).toEuclideanLin (H.toEuclideanLin g)) y := by
        rfl
      _ = inner ℝ g y := by
        rw [nonsing_inv_toEuclideanLin_comp H hH]
  have hright :
      B (H.toEuclideanLin g) (H.toEuclideanLin g) =
        inner ℝ (H.toEuclideanLin g) g := by
    -- The same cancellation identifies the comparison factor with `⟪H g, g⟫`.
    calc
      B (H.toEuclideanLin g) (H.toEuclideanLin g) =
          inner ℝ ((H⁻¹).toEuclideanLin (H.toEuclideanLin g)) (H.toEuclideanLin g) := by
            rfl
      _ = inner ℝ g (H.toEuclideanLin g) := by
        rw [nonsing_inv_toEuclideanLin_comp H hH]
      _ = inner ℝ (H.toEuclideanLin g) g := by
        rw [real_inner_comm]
  rw [hleft, hright, mul_comm] at hcs
  exact hcs

/-- After normalizing the cut pairing by `⟪H g, g⟫^{1/2}`, the resulting
inverse quadratic expression is at most `1`. -/
private theorem center_cut_update_scalar_bound
    {u t : ℝ} (hn : 1 < n) (ht : t ≤ 1) (hu_nonpos : u ≤ 0) (hu_sq : u ^ (2 : ℕ) ≤ t) :
    ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
        (t + (2 / ((n : ℝ) - 1)) * (u ^ (2 : ℕ) + u) +
          1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) ≤ 1 := by
  -- First note that `u ∈ [-1, 0]`, so `u² + u ≤ 0` and the mixed term is harmless.
  have hn_real : 1 < (n : ℝ) := by
    exact_mod_cast hn
  have hden_pos : 0 < ((n : ℝ) - 1) := by
    linarith
  have hsq_le_one : u ^ (2 : ℕ) ≤ 1 := le_trans hu_sq ht
  have hu_ge_neg_one : -1 ≤ u := by
    nlinarith
  have hquad_nonpos : u ^ (2 : ℕ) + u ≤ 0 := by
    nlinarith
  have hcoef_nonneg : 0 ≤ 2 / ((n : ℝ) - 1) := by
    positivity
  have hmain :
      t + (2 / ((n : ℝ) - 1)) * (u ^ (2 : ℕ) + u) +
          1 / (((n : ℝ) ^ (2 : ℕ)) - 1) ≤
        t + 1 / (((n : ℝ) ^ (2 : ℕ)) - 1) := by
    nlinarith
  have hsq_pos : 0 < ((n : ℝ) ^ (2 : ℕ)) := by
    positivity
  have hsq_sub_pos : 0 < ((n : ℝ) ^ (2 : ℕ)) - 1 := by
    nlinarith
  have hscale_nonneg :
      0 ≤ (((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ)) := by
    positivity
  have hstep1 :
      ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (t + (2 / ((n : ℝ) - 1)) * (u ^ (2 : ℕ) + u) +
            1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) ≤
        ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (t + 1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) := by
    gcongr
  have hstep2 :
      ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (t + 1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) ≤
        ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (1 + 1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) := by
    gcongr
  have hfinal :
      ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (1 + 1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) = 1 := by
    field_simp [show ((n : ℝ) ^ (2 : ℕ)) ≠ 0 by positivity,
      show (((n : ℝ) ^ (2 : ℕ)) - 1) ≠ 0 by positivity]
    ring
  exact le_trans hstep1 (le_trans hstep2 (by rw [hfinal]))

/-- A positive-definite shape has strictly positive Euclidean quadratic form at every
nonzero normal. -/
private theorem ellipsoidUpdate_quadratic_pos
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) :
    0 < inner ℝ (H.toEuclideanLin g) g := by
  have hg_coord : g.ofLp ≠ 0 := by
    intro hg_zero
    apply hg
    exact congrArg (WithLp.toLp 2) hg_zero
  rw [real_inner_comm, Matrix.inner_toEuclideanLin_eq_dotProduct_mulVec]
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hg_coord

/-- The center-cut update shifts the center along the negative matrix image of the cut normal,
scaled by the inverse square root of its quadratic form and by `1 / (n + 1)`. -/
@[expose] def updatedEllipsoidCenter (H : Matrix (Fin n) (Fin n) ℝ) (xBar g : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let Hg := H.toEuclideanLin g
  xBar - ((n : ℝ) + 1)⁻¹ • ((Real.sqrt (inner ℝ Hg g))⁻¹ • Hg)

namespace EllipsoidNotation

scoped notation:max "x̄₊(" H ", " xBar ", " g ")" => updatedEllipsoidCenter H xBar g

end EllipsoidNotation

/-- The center-cut shape update subtracts a normalized outer product of the matrix image of
the cut normal and scales the resulting matrix by `n^2 / (n^2 - 1)`. -/
@[expose] def updatedEllipsoidMatrix (H : Matrix (Fin n) (Fin n) ℝ) (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let Hg := H.toEuclideanLin g
  ((((n : ℝ) ^ (2 : ℕ)) / (((n : ℝ) ^ (2 : ℕ)) - 1)) : ℝ) •
    (H - (((2 : ℝ) / ((n : ℝ) + 1)) / inner ℝ Hg g) • vecMulVec Hg Hg)

namespace EllipsoidNotation

scoped notation:max "H₊(" H ", " g ")" => updatedEllipsoidMatrix H g

end EllipsoidNotation

/-- The original matrix also cancels the inverse matrix on Euclidean
vectors. -/
private theorem toEuclideanLin_nonsing_inv_comp
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    H.toEuclideanLin ((H⁻¹).toEuclideanLin x) = x := by
  -- Convert the Euclidean action back to matrix `mulVec` and cancel with the left inverse.
  have hHdet : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  have hmul : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHdet
  rw [Matrix.toEuclideanLin_mul_apply, hmul]
  simp

/-- For a Hermitian real matrix, right multiplication by the matrix
agrees with the Euclidean action of that matrix. -/
private theorem vecMul_eq_toEuclideanLin_of_isHermitian
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ᵥ* A = (A.toEuclideanLin x).ofLp := by
  -- Rewrite the row action as multiplication by the transpose, then use Hermitian symmetry.
  have hAT : Aᵀ = A := by
    simpa using hA.eq
  simpa [Matrix.ofLp_toLpLin, hAT] using (Matrix.vecMul_transpose Aᵀ x.ofLp)

/-- The rank-one matrix `ggᵀ` contributes exactly the square of the
pairing `⟪g, z⟫`. -/
private theorem vecMulVec_quadratic (g z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((Matrix.vecMulVec g g).toEuclideanLin z) z = (inner ℝ g z) ^ (2 : ℕ) := by
  -- The outer product acts by sending `z` to `⟪g, z⟫ g`.
  have hmul : ((Matrix.vecMulVec g g).toEuclideanLin z).ofLp = (inner ℝ g z) • g.ofLp := by
    have hinner : inner ℝ g z = g.ofLp ⬝ᵥ z.ofLp := by
      have hraw := EuclideanSpace.inner_eq_star_dotProduct g z
      simpa [dotProduct_comm] using hraw
    simp [Matrix.ofLp_toLpLin, Matrix.vecMulVec_mulVec, hinner]
  have hin : ((Matrix.vecMulVec g g).toEuclideanLin z) = (inner ℝ g z) • g := by
    ext i
    simpa using congrArg (fun v : Fin n → ℝ ↦ v i) hmul
  calc
    inner ℝ ((Matrix.vecMulVec g g).toEuclideanLin z) z = inner ℝ ((inner ℝ g z) • g) z := by
      rw [hin]
    _ = (inner ℝ g z) * inner ℝ g z := by
      simp [real_inner_smul_left]
    _ = (inner ℝ g z) ^ (2 : ℕ) := by
      ring

/-- For a positive-definite shape and nonzero normal in dimension greater than one, the
updated inverse is a scaled rank-one correction of the original inverse. -/
private theorem updatedEllipsoidMatrix_inv_formula
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n) :
    (H₊(H, g))⁻¹ =
      ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) •
        (H⁻¹ + ((((2 : ℝ) / ((n : ℝ) - 1)) / inner ℝ (H.toEuclideanLin g) g)) •
          Matrix.vecMulVec g g) := by
  -- Verify the displayed inverse by right multiplication.
  let q : ℝ := inner ℝ (H.toEuclideanLin g) g
  let β : ℝ := (((2 : ℝ) / ((n : ℝ) + 1)) / q)
  let γ : ℝ := (((2 : ℝ) / ((n : ℝ) - 1)) / q)
  let α : ℝ := (((n : ℝ) ^ (2 : ℕ)) / (((n : ℝ) ^ (2 : ℕ)) - 1))
  let c : ℝ := ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ)))
  let Hg : EuclideanSpace ℝ (Fin n) := H.toEuclideanLin g
  let K : Matrix (Fin n) (Fin n) ℝ := H - β • Matrix.vecMulVec Hg Hg
  let B : Matrix (Fin n) (Fin n) ℝ := H⁻¹ + γ • Matrix.vecMulVec g g
  have hq_pos : 0 < q := by
    simpa [q] using ellipsoidUpdate_quadratic_pos H hH hg
  have hn_real : (1 : ℝ) < n := by
    exact_mod_cast hn
  have hαc : α * c = 1 := by
    have hsq_ne : ((n : ℝ) ^ (2 : ℕ)) ≠ 0 := by
      positivity
    have hsq_sub_ne : (((n : ℝ) ^ (2 : ℕ)) - 1) ≠ 0 := by
      nlinarith
    dsimp [α, c]
    field_simp [hsq_ne, hsq_sub_ne]
  have hcore : K * B = 1 := by
    have hHdet : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
    have hrowInv : Hg.ofLp ᵥ* H⁻¹ = g.ofLp := by
      rw [vecMul_eq_toEuclideanLin_of_isHermitian H⁻¹ hH.inv.isHermitian,
        show Hg = H.toEuclideanLin g from rfl, nonsing_inv_toEuclideanLin_comp H hH]
    have hdot : g.ofLp ⬝ᵥ Hg.ofLp = q := by
      have hinner := EuclideanSpace.inner_eq_star_dotProduct g Hg
      calc
        g.ofLp ⬝ᵥ Hg.ofLp = inner ℝ g Hg := by
          simpa [dotProduct_comm] using hinner.symm
        _ = q := by
          simp [Hg, q, real_inner_comm]
    have hcore' :
        K * B = 1 + (γ - β - β * γ * q) • Matrix.vecMulVec Hg g := by
      have hmul₁ : H * (γ • Matrix.vecMulVec g g) = γ • Matrix.vecMulVec Hg g := by
        rw [Matrix.mul_smul, Matrix.mul_vecMulVec]
        simp [Hg]
      have hmul₂ : (β • Matrix.vecMulVec Hg Hg) * H⁻¹ = β • Matrix.vecMulVec Hg g := by
        rw [smul_mul_assoc, Matrix.vecMulVec_mul, hrowInv]
      have hmul₃ :
          (β • Matrix.vecMulVec Hg Hg) * (γ • Matrix.vecMulVec g g) =
            (β * γ * q) • Matrix.vecMulVec Hg g := by
        have hdot' : Hg.ofLp ⬝ᵥ g.ofLp = q := by
          simpa [dotProduct_comm] using hdot
        rw [smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec, hdot']
        simp [smul_smul, mul_assoc]
      calc
        K * B
            = H * H⁻¹ + H * (γ • Matrix.vecMulVec g g)
                - (β • Matrix.vecMulVec Hg Hg) * H⁻¹
                - (β • Matrix.vecMulVec Hg Hg) * (γ • Matrix.vecMulVec g g) := by
                  dsimp [K, B]
                  rw [sub_mul, mul_add, mul_add]
                  abel
        _ = 1 + γ • Matrix.vecMulVec Hg g
                - β • Matrix.vecMulVec Hg g
                - (β * γ * q) • Matrix.vecMulVec Hg g := by
                  rw [Matrix.mul_nonsing_inv H hHdet, hmul₁, hmul₂, hmul₃]
        _ = 1 + (γ - β - β * γ * q) • Matrix.vecMulVec Hg g := by
          ext i j
          simp [sub_eq_add_neg]
          ring
    have hcoef : γ - β - β * γ * q = 0 := by
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      have hnm1_ne : ((n : ℝ) - 1) ≠ 0 := by
        linarith
      have hnp1_ne : ((n : ℝ) + 1) ≠ 0 := by
        positivity
      dsimp [β, γ]
      field_simp [hq_ne, hnm1_ne, hnp1_ne]
      ring
    rw [hcore', hcoef, zero_smul, add_zero]
  have hright : H₊(H, g) * (c • B) = 1 := by
    calc
      H₊(H, g) * (c • B)
          = (α • K) * (c • B) := by
              simp [updatedEllipsoidMatrix, α, β, q, Hg, K]
      _ = (α * c) • (K * B) := by
        rw [smul_mul_smul]
      _ = 1 := by
        simp [hαc, hcore]
  simpa [c, B, γ] using (inv_eq_right_inv hright : (H₊(H, g))⁻¹ = c • B)

/-- The center-cut shape update preserves positive definiteness in dimension greater than one
when the cut normal is nonzero. -/
theorem updatedEllipsoidMatrix_posDef
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n) :
    (H₊(H, g)).PosDef := by
  -- The inverse formula exhibits `H₊⁻¹` as a positive scalar multiple of a positive-definite
  -- matrix plus a positive-semidefinite rank-one correction.
  have hInv :
      (H₊(H, g))⁻¹ =
        ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) •
          (H⁻¹ + ((((2 : ℝ) / ((n : ℝ) - 1)) / inner ℝ (H.toEuclideanLin g) g)) •
            Matrix.vecMulVec g g) :=
    updatedEllipsoidMatrix_inv_formula H hH g hg hn
  have hn_real : (1 : ℝ) < n := by
    exact_mod_cast hn
  have hnm1_pos : 0 < (n : ℝ) - 1 := by
    linarith
  have hq_pos : 0 < inner ℝ (H.toEuclideanLin g) g := by
    exact ellipsoidUpdate_quadratic_pos H hH hg
  have hgamma_nonneg :
      0 ≤ (((2 : ℝ) / ((n : ℝ) - 1)) / inner ℝ (H.toEuclideanLin g) g) := by
    positivity
  have hsum_pos :
      (H⁻¹ + ((((2 : ℝ) / ((n : ℝ) - 1)) / inner ℝ (H.toEuclideanLin g) g)) •
        Matrix.vecMulVec g g).PosDef := by
    -- Add the positive-semidefinite rank-one term to the positive-definite inverse `H⁻¹`.
    exact hH.inv.add_posSemidef ((Matrix.posSemidef_vecMulVec_self_star g).smul hgamma_nonneg)
  have hscale_pos :
      0 < ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) := by
    have hsq_pos : 0 < (n : ℝ) ^ (2 : ℕ) := by
      positivity
    have hsq_sub_pos : 0 < (n : ℝ) ^ (2 : ℕ) - 1 := by
      nlinarith
    positivity
  have hInvPos : (H₊(H, g))⁻¹.PosDef := by
    rw [hInv]
    exact hsum_pos.smul hscale_pos
  exact Matrix.posDef_inv_iff.mp hInvPos

/-- The determinant of the rank-one updated shape is the original determinant times an
explicit factor depending only on the dimension. -/
private theorem updatedEllipsoidMatrix_det_ratio
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n) :
    (H₊(H, g)).det =
      ((((n : ℝ) ^ (2 : ℕ)) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
        (((n : ℝ) - 1) / ((n : ℝ) + 1)) * H.det := by
  let q : ℝ := inner ℝ (H.toEuclideanLin g) g
  let β : ℝ := (((2 : ℝ) / ((n : ℝ) + 1)) / q)
  let α : ℝ := (((n : ℝ) ^ (2 : ℕ)) / (((n : ℝ) ^ (2 : ℕ)) - 1))
  let Hg : EuclideanSpace ℝ (Fin n) := H.toEuclideanLin g
  have hq_pos : 0 < q := by
    simpa [q] using ellipsoidUpdate_quadratic_pos H hH hg
  have hHdet : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH.det_pos)
  have hrowInv : Hg.ofLp ᵥ* H⁻¹ = g.ofLp := by
    rw [vecMul_eq_toEuclideanLin_of_isHermitian H⁻¹ hH.inv.isHermitian,
      show Hg = H.toEuclideanLin g from rfl, nonsing_inv_toEuclideanLin_comp H hH]
  have hrowMul :
      Matrix.replicateRow (Fin 1) Hg * H⁻¹ = Matrix.replicateRow (Fin 1) g := by
    ext i j
    change (Hg.ofLp ᵥ* H⁻¹) j = g.ofLp j
    exact congrFun hrowInv j
  have hdot : g.ofLp ⬝ᵥ Hg.ofLp = q := by
    have hinner := EuclideanSpace.inner_eq_star_dotProduct g Hg
    calc
      g.ofLp ⬝ᵥ Hg.ofLp = inner ℝ g Hg := by
        simpa [dotProduct_comm] using hinner.symm
      _ = q := by
        simp [Hg, q, real_inner_comm]
  have hdecay :
      (1 + Matrix.replicateRow (Fin 1) Hg * H⁻¹ * Matrix.replicateCol (Fin 1) (-(β • Hg))).det =
        (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
    -- Collapse the `1 × 1` correction term to the scalar `1 - β q = (n - 1)/(n + 1)`.
    have hcore :
        Matrix.replicateRow (Fin 1) Hg * H⁻¹ * Matrix.replicateCol (Fin 1) (-(β • Hg)) =
          !![-β * q] := by
      rw [hrowMul]
      ext i j
      fin_cases i
      fin_cases j
      rw [Matrix.replicateRow_mul_replicateCol_apply]
      simp [q, hdot]
    rw [hcore, Matrix.det_fin_one]
    simp
    dsimp [β]
    field_simp [q, show ((n : ℝ) + 1) ≠ 0 by positivity, show q ≠ 0 by linarith]
    ring
  have hcoreEq :
      H - β • Matrix.vecMulVec Hg Hg =
        H + Matrix.replicateCol (Fin 1) (-(β • Hg)) * Matrix.replicateRow (Fin 1) Hg := by
    ext i j
    simp [β, Hg, Matrix.vecMulVec_eq (Fin 1), Matrix.mul_apply, sub_eq_add_neg]
    ring
  -- Rewrite `H₊` as a scalar multiple of the rank-one perturbation and apply the matrix
  -- determinant lemma to the unscaled core.
  calc
    (H₊(H, g)).det
        = α ^ n * (H + Matrix.replicateCol (Fin 1) (-(β • Hg)) * Matrix.replicateRow (Fin 1) Hg).det := by
            rw [updatedEllipsoidMatrix, hcoreEq, Matrix.det_smul]
            simp [α]
    _ = α ^ n * (H.det * (1 + Matrix.replicateRow (Fin 1) Hg * H⁻¹ *
          Matrix.replicateCol (Fin 1) (-(β • Hg))).det) := by
          exact congrArg (fun d : ℝ ↦ α ^ n * d)
            (Matrix.det_add_replicateCol_mul_replicateRow (ι := Fin 1)
              (A := H) hHdet (-(β • Hg)).ofLp Hg.ofLp)
    _ = α ^ n * (H.det * (((n : ℝ) - 1) / ((n : ℝ) + 1))) := by
          rw [hdecay]
    _ = ((((n : ℝ) ^ (2 : ℕ)) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
          (((n : ℝ) - 1) / ((n : ℝ) + 1)) * H.det := by
          rw [mul_assoc]
          congr 1
          ring

/-- The exact determinant ratio is bounded by the standard decay factor. -/
private theorem updatedEllipsoid_detRatio_le_decayFactor
    (hn : 1 < n) :
    Real.sqrt ((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
      (((n : ℝ) - 1) / ((n : ℝ) + 1))) ≤
      Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((n : ℝ) / 2) := by
  let base : ℝ := 1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))
  let a : ℝ := 1 - 2 / ((n : ℝ) * ((n : ℝ) + 1))
  let c : ℝ := ((n : ℝ) ^ (2 : ℕ)) / (((n : ℝ) ^ (2 : ℕ)) - 1)
  have hpow_pos : 0 < (((n : ℝ) + 1) ^ (2 : ℕ)) := by
    positivity
  have hpow_ge_one : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 : ℕ) := by
    have hn_nonneg : (0 : ℝ) ≤ n := by
      exact_mod_cast Nat.zero_le n
    nlinarith
  have hbase_nonneg : 0 ≤ base := by
    have h_inv_le : 1 / (((n : ℝ) + 1) ^ (2 : ℕ)) ≤ (1 : ℝ) := by
      refine (div_le_iff₀ hpow_pos).2 ?_
      simpa using hpow_ge_one
    dsimp [base]
    nlinarith
  have hc0 : 0 ≤ c := by
    dsimp [c]
    have : 0 < ((n : ℝ) ^ (2 : ℕ)) - 1 := by
      nlinarith [show (1 : ℝ) < n by exact_mod_cast hn]
    positivity
  have hc_nonneg : 0 ≤ c ^ n := pow_nonneg hc0 _
  have haux : -2 ≤ (-2 / ((n : ℝ) * ((n : ℝ) + 1))) := by
    have hm : 1 ≤ (n : ℝ) * ((n : ℝ) + 1) := by
      nlinarith [show (1 : ℝ) < n by exact_mod_cast hn]
    have hm_pos : 0 < (n : ℝ) * ((n : ℝ) + 1) := by
      positivity
    refine (le_div_iff₀ hm_pos).2 ?_
    nlinarith
  have hpow := one_add_mul_le_pow haux n
  have hlin : ((n : ℝ) - 1) / ((n : ℝ) + 1) =
      1 + (n : ℝ) * (-2 / ((n : ℝ) * ((n : ℝ) + 1))) := by
    have hn_ne : (n : ℝ) ≠ 0 := by
      nlinarith [show (1 : ℝ) < n by exact_mod_cast hn]
    have hnp1_ne : ((n : ℝ) + 1) ≠ 0 := by
      nlinarith
    field_simp [hn_ne, hnp1_ne]
    ring
  have hbernoulli : ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ a ^ n := by
    -- Bernoulli gives the scalar decay estimate.
    calc
      ((n : ℝ) - 1) / ((n : ℝ) + 1) = 1 + (n : ℝ) * (-2 / ((n : ℝ) * ((n : ℝ) + 1))) := hlin
      _ ≤ (1 + -2 / ((n : ℝ) * ((n : ℝ) + 1))) ^ n := hpow
      _ = a ^ n := by
        congr 1
        ring
  have hratio_le : c ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ base ^ n := by
    have hmul := mul_le_mul_of_nonneg_left hbernoulli hc_nonneg
    have hident : c * a = base := by
      dsimp [a, c, base]
      have hn_sq_ne : ((n : ℝ) ^ (2 : ℕ)) - 1 ≠ 0 := by
        nlinarith [show (1 : ℝ) < n by exact_mod_cast hn]
      have hn_ne : (n : ℝ) ≠ 0 := by
        nlinarith [show (1 : ℝ) < n by exact_mod_cast hn]
      have hnp1_ne : ((n : ℝ) + 1) ≠ 0 := by
        nlinarith
      field_simp [hn_sq_ne, hn_ne, hnp1_ne]
      ring
    calc
      c ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ c ^ n * a ^ n := hmul
      _ = (c * a) ^ n := by rw [← mul_pow]
      _ = base ^ n := by rw [hident]
  have hsqrt := Real.sqrt_le_sqrt hratio_le
  have hrpow : Real.rpow base ((n : ℝ) / 2) = Real.sqrt (base ^ n) := by
    calc
      Real.rpow base ((n : ℝ) / 2) = Real.rpow base ((n : ℝ) * (1 / 2 : ℝ)) := by
        congr
        ring
      _ = Real.rpow (Real.rpow base (n : ℝ)) (1 / 2 : ℝ) := by
        simpa using (Real.rpow_mul hbase_nonneg (n : ℝ) (1 / 2 : ℝ))
      _ = Real.rpow (base ^ n) (1 / 2 : ℝ) := by
        simp [Real.rpow_natCast]
      _ = Real.sqrt (base ^ n) := by
        exact (Real.sqrt_eq_rpow (base ^ n)).symm
  calc
    Real.sqrt ((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
        (((n : ℝ) - 1) / ((n : ℝ) + 1))) ≤ Real.sqrt (base ^ n) := hsqrt
    _ = Real.rpow base ((n : ℝ) / 2) := hrpow.symm
    _ = Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((n : ℝ) / 2) := by
      rfl

/-- Shifting by the updated center adds the normalized `⟪H g, g⟫`
term to the cut pairing. -/
private theorem shifted_cut_pairing_eq
    (H : Matrix (Fin n) (Fin n) ℝ) (g y : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    inner ℝ g (y + δ • H.toEuclideanLin g) =
      inner ℝ g y + δ * inner ℝ (H.toEuclideanLin g) g := by
  -- Expand the shifted pairing once so the main proof can work with the normalized scalar `u`.
  calc
    inner ℝ g (y + δ • H.toEuclideanLin g)
      = inner ℝ g y + inner ℝ g (δ • H.toEuclideanLin g) := by
          rw [inner_add_right]
    _ = inner ℝ g y + δ * inner ℝ g (H.toEuclideanLin g) := by
          rw [inner_smul_right]
    _ = inner ℝ g y + δ * inner ℝ (H.toEuclideanLin g) g := by
          rw [show inner ℝ g (H.toEuclideanLin g) = inner ℝ (H.toEuclideanLin g) g by
            rw [real_inner_comm]]

/-- Shifting by the updated center expands the original quadratic form
into the old quadratic term plus the mixed and squared shift terms. -/
private theorem shifted_inverse_quadratic_eq
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (g y : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    inner ℝ ((H⁻¹).toEuclideanLin (y + δ • H.toEuclideanLin g)) (y + δ • H.toEuclideanLin g) =
      inner ℝ ((H⁻¹).toEuclideanLin y) y + 2 * δ * inner ℝ g y +
        δ ^ (2 : ℕ) * inner ℝ (H.toEuclideanLin g) g := by
  have hsymm : (matrixBilin H⁻¹).IsSymm :=
    (LinearMap.BilinForm.isSymm_iff).2 (matrixBilin_isSymm_of_posDef H⁻¹ hH.inv)
  have hcross :
      inner ℝ ((H⁻¹).toEuclideanLin y) (H.toEuclideanLin g) = inner ℝ g y := by
    -- Symmetry moves the inverse off `y`, and then `H⁻¹ (H g) = g`.
    calc
      inner ℝ ((H⁻¹).toEuclideanLin y) (H.toEuclideanLin g)
          = matrixBilin H⁻¹ y (H.toEuclideanLin g) := by
              rfl
      _ = matrixBilin H⁻¹ (H.toEuclideanLin g) y := by
            exact hsymm.eq _ _
      _ = inner ℝ ((H⁻¹).toEuclideanLin (H.toEuclideanLin g)) y := by
            rfl
      _ = inner ℝ g y := by
            rw [nonsing_inv_toEuclideanLin_comp H hH]
  -- Expand the quadratic form after the shift and identify the mixed terms.
  calc
    inner ℝ ((H⁻¹).toEuclideanLin (y + δ • H.toEuclideanLin g)) (y + δ • H.toEuclideanLin g)
      = inner ℝ (((H⁻¹).toEuclideanLin y) + δ • g) (y + δ • H.toEuclideanLin g) := by
          rw [LinearMap.map_add, LinearMap.map_smul, nonsing_inv_toEuclideanLin_comp H hH]
    _ = inner ℝ ((H⁻¹).toEuclideanLin y) y +
          inner ℝ ((H⁻¹).toEuclideanLin y) (δ • H.toEuclideanLin g) +
          (inner ℝ (δ • g) y + inner ℝ (δ • g) (δ • H.toEuclideanLin g)) := by
            rw [inner_add_left, inner_add_right, inner_add_right]
    _ = inner ℝ ((H⁻¹).toEuclideanLin y) y +
          δ * inner ℝ ((H⁻¹).toEuclideanLin y) (H.toEuclideanLin g) +
          (δ * inner ℝ g y + δ * (δ * inner ℝ g (H.toEuclideanLin g))) := by
            rw [inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right]
            simp
    _ = inner ℝ ((H⁻¹).toEuclideanLin y) y +
          δ * inner ℝ g y +
          (δ * inner ℝ g y + δ * (δ * inner ℝ g (H.toEuclideanLin g))) := by
            rw [hcross]
    _ = inner ℝ ((H⁻¹).toEuclideanLin y) y + 2 * δ * inner ℝ g y +
          δ ^ (2 : ℕ) * inner ℝ (H.toEuclideanLin g) g := by
            rw [show inner ℝ g (H.toEuclideanLin g) = inner ℝ (H.toEuclideanLin g) g by
              rw [real_inner_comm]]
            ring_nf

/-- After shifting to the updated center, the updated quadratic form
is the normalized sum of the old quadratic term and the cut-pairing corrections. -/
private theorem updated_shifted_quadratic_eq
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (g y : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n)
    (q δ u t : ℝ)
    (hq : q = inner ℝ (H.toEuclideanLin g) g)
    (hδ : δ = ((n : ℝ) + 1)⁻¹ * (Real.sqrt q)⁻¹)
    (hu : u = (Real.sqrt q)⁻¹ * inner ℝ g y)
    (ht : t = inner ℝ ((H⁻¹).toEuclideanLin y) y) :
    inner ℝ (((H₊(H, g))⁻¹).toEuclideanLin (y + δ • H.toEuclideanLin g))
      (y + δ • H.toEuclideanLin g) =
      ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
        (t + (2 / ((n : ℝ) - 1)) * (u ^ (2 : ℕ) + u) +
          1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) := by
  subst q δ u t
  have hq_pos : 0 < inner ℝ (H.toEuclideanLin g) g := ellipsoidUpdate_quadratic_pos H hH hg
  have hq_ne : inner ℝ (H.toEuclideanLin g) g ≠ 0 := ne_of_gt hq_pos
  have hsqrt_pos : 0 < Real.sqrt (inner ℝ (H.toEuclideanLin g) g) := Real.sqrt_pos.2 hq_pos
  have hsqrt_ne : Real.sqrt (inner ℝ (H.toEuclideanLin g) g) ≠ 0 := ne_of_gt hsqrt_pos
  have hn_real : (1 : ℝ) < n := by
    exact_mod_cast hn
  have hnm1_ne : (n : ℝ) - 1 ≠ 0 := by
    linarith
  have hnp1_ne : (n : ℝ) + 1 ≠ 0 := by
    positivity
  have hsq_sub_ne : ((n : ℝ) ^ (2 : ℕ)) - 1 ≠ 0 := by
    nlinarith
  have hscale_apply
      (A : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
      ((c • A).toEuclideanLin z) = c • (A.toEuclideanLin z) := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hadd_apply
      (A B : Matrix (Fin n) (Fin n) ℝ) (z : EuclideanSpace ℝ (Fin n)) :
      ((A + B).toEuclideanLin z) = A.toEuclideanLin z + B.toEuclideanLin z := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  -- Rewrite the updated inverse form into the shifted old quadratic term plus the rank-one term.
  calc
    inner ℝ
        (((H₊(H, g))⁻¹).toEuclideanLin
          (y + (((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) •
            H.toEuclideanLin g))
        (y + (((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) •
          H.toEuclideanLin g)
      =
        ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (inner ℝ
            ((H⁻¹).toEuclideanLin
              (y + (((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) •
                H.toEuclideanLin g))
            (y + (((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) •
              H.toEuclideanLin g) +
            ((((2 : ℝ) / ((n : ℝ) - 1)) / inner ℝ (H.toEuclideanLin g) g) *
              inner ℝ
                ((Matrix.vecMulVec g g).toEuclideanLin
                  (y + (((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) •
                    H.toEuclideanLin g))
                (y + (((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) •
                  H.toEuclideanLin g))) := by
          rw [updatedEllipsoidMatrix_inv_formula H hH g hg hn]
          rw [hscale_apply]
          rw [inner_smul_left]
          rw [hadd_apply]
          rw [inner_add_left]
          rw [hscale_apply]
          rw [inner_smul_left]
          simp
    _ =
        ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (inner ℝ ((H⁻¹).toEuclideanLin y) y +
            2 * ((((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹)) *
              inner ℝ g y +
            ((((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) ^ (2 : ℕ)) *
              inner ℝ (H.toEuclideanLin g) g +
            ((((2 : ℝ) / ((n : ℝ) - 1)) / inner ℝ (H.toEuclideanLin g) g) *
              (inner ℝ g y +
                (((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹) *
                  inner ℝ (H.toEuclideanLin g) g) ^ (2 : ℕ))) := by
          rw [shifted_inverse_quadratic_eq H hH g y
            ((((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹))]
          rw [vecMulVec_quadratic]
          rw [shifted_cut_pairing_eq H g y
            ((((n : ℝ) + 1)⁻¹ * (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹))]
    _ =
        ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
          (inner ℝ ((H⁻¹).toEuclideanLin y) y +
            (2 / ((n : ℝ) - 1)) *
              (((Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹ * inner ℝ g y) ^ (2 : ℕ) +
                (Real.sqrt (inner ℝ (H.toEuclideanLin g) g))⁻¹ * inner ℝ g y) +
            1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) := by
          set a : ℝ := inner ℝ g y with ha
          set s : ℝ := Real.sqrt (inner ℝ (H.toEuclideanLin g) g) with hs
          set r : ℝ := inner ℝ ((H⁻¹).toEuclideanLin y) y with hr
          have hs_ne : s ≠ 0 := by
            rw [hs]
            exact hsqrt_ne
          have hs_sq : s ^ (2 : ℕ) = inner ℝ (H.toEuclideanLin g) g := by
            rw [hs]
            exact Real.sq_sqrt hq_pos.le
          rw [hs_sq.symm]
          field_simp [hs_ne, hnm1_ne, hnp1_ne, hsq_sub_ne]
          ring_nf

/-- The explicit determinant ratio transports directly to the stated
volume decay bound for the updated affine ellipsoid. -/
private theorem updated_affineEllipsoid_volume_le_decayFactor
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (xBar g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n) :
    (volume (E(H₊(H, g), x̄₊(H, xBar, g)))).toReal ≤
      Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((n : ℝ) / 2) *
        (volume (E(H, xBar))).toReal := by
  have hHplus : (H₊(H, g)).PosDef := updatedEllipsoidMatrix_posDef H hH g hg hn
  have hvol_plus :=
    affineEllipsoid_volume_eq_sqrt_det_mul_closedBall
      (H₊(H, g)) (x̄₊(H, xBar, g)) hHplus
  have hvol :=
    affineEllipsoid_volume_eq_sqrt_det_mul_closedBall H xBar hH
  have hratio :=
    updatedEllipsoid_detRatio_le_decayFactor (n := n) hn
  have hdet_ratio :=
    updatedEllipsoidMatrix_det_ratio H hH g hg hn
  have hn_real : (1 : ℝ) < n := by
    exact_mod_cast hn
  have hratio_nonneg :
      0 ≤ ((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
        (((n : ℝ) - 1) / ((n : ℝ) + 1))) := by
    have hpow_nonneg :
        0 ≤ (((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) := by
      have hbase_nonneg :
          0 ≤ ((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) := by
        have hden_pos : 0 < (((n : ℝ) ^ (2 : ℕ)) - 1) := by
          nlinarith
        positivity
      exact pow_nonneg hbase_nonneg _
    have hfrac_nonneg : 0 ≤ (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
      have hnm1_nonneg : 0 ≤ (n : ℝ) - 1 := by
        linarith
      have hnp1_pos : 0 < (n : ℝ) + 1 := by
        positivity
      exact div_nonneg hnm1_nonneg hnp1_pos.le
    exact mul_nonneg hpow_nonneg hfrac_nonneg
  have hball_nonneg :
      0 ≤ (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := ENNReal.toReal_nonneg
  have hsqrtH_nonneg : 0 ≤ Real.sqrt H.det := Real.sqrt_nonneg _
  have hfactor_nonneg :
      0 ≤ Real.sqrt H.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    mul_nonneg hsqrtH_nonneg hball_nonneg
  -- Rewrite both ellipsoid volumes through the determinant, then isolate the common factor.
  rw [hvol_plus, hvol, hdet_ratio]
  calc
    Real.sqrt
        ((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
          (((n : ℝ) - 1) / ((n : ℝ) + 1)) * H.det) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
      =
        (Real.sqrt
            ((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
              (((n : ℝ) - 1) / ((n : ℝ) + 1))) *
          Real.sqrt H.det) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
          have hsqrt_mul :
              Real.sqrt
                  (((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
                    (((n : ℝ) - 1) / ((n : ℝ) + 1))) * H.det) =
                Real.sqrt
                  ((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
                    (((n : ℝ) - 1) / ((n : ℝ) + 1))) * Real.sqrt H.det := by
            simpa [mul_assoc] using
              (Real.sqrt_mul hratio_nonneg H.det)
          rw [hsqrt_mul]
    _ =
        Real.sqrt
            ((((n : ℝ) ^ (2 : ℕ) / (((n : ℝ) ^ (2 : ℕ)) - 1)) ^ n) *
              (((n : ℝ) - 1) / ((n : ℝ) + 1))) *
          (Real.sqrt H.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
            ring
    _ ≤ Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((n : ℝ) / 2) *
          (Real.sqrt H.det * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal) := by
            exact mul_le_mul_of_nonneg_right hratio hfactor_nonneg

-- Translate by the center and normalize by the square root of the cut quadratic form.
-- The shifted inverse quadratic form then gives containment by a scalar inequality.
-- The volume estimate follows from the rank-one determinant formula.
/-- In dimension `n > 1`, a positive-definite ellipsoid cut through its center with a nonzero
normal `g` has its closed cut contained in the rank-one updated ellipsoid. The Lebesgue volume
of the updated ellipsoid is at most `(1 - 1 / (n + 1)^2)^(n / 2)` times the original volume. -/
theorem centerCutEllipsoid_subset_updatedEllipsoid_and_volume_le
    (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.PosDef) (xBar g : EuclideanSpace ℝ (Fin n)) (hg : g ≠ 0) (hn : 1 < n) :
    E₊(H, xBar, g) ⊆ E(H₊(H, g), x̄₊(H, xBar, g)) ∧
      ((volume (E(H₊(H, g), x̄₊(H, xBar, g)))).toReal ≤
        Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((n : ℝ) / 2) *
          (volume (E(H, xBar))).toReal) := by
  constructor
  · intro x hx
    obtain ⟨hxEllipsoid, hxCut⟩ := mem_centerCutEllipsoid_iff.mp hx
    set y : EuclideanSpace ℝ (Fin n) := x - xBar with hy
    set q : ℝ := inner ℝ (H.toEuclideanLin g) g with hq
    set δ : ℝ := ((n : ℝ) + 1)⁻¹ * (Real.sqrt q)⁻¹ with hδ
    set u : ℝ := (Real.sqrt q)⁻¹ * inner ℝ g y with hu
    set t : ℝ := inner ℝ ((H⁻¹).toEuclideanLin y) y with ht
    have hq_pos : 0 < q := by
      rw [hq]
      exact ellipsoidUpdate_quadratic_pos H hH hg
    have hyE : t ≤ 1 := by
      simpa [mem_affineEllipsoid_iff, hy, ht] using hxEllipsoid
    have hyCut : inner ℝ g y ≤ 0 := by
      simpa [hy] using hxCut
    have hu_nonpos : u ≤ 0 := by
      have hsqrt_inv_nonneg : 0 ≤ (Real.sqrt q)⁻¹ := by
        positivity
      exact by
        rw [hu]
        exact mul_nonpos_of_nonneg_of_nonpos hsqrt_inv_nonneg hyCut
    have hpair_sq : (inner ℝ g y) ^ (2 : ℕ) ≤ q * t := by
      rw [hq, ht]
      simpa [hy, mul_comm] using cut_pairing_sq_le H hH g y
    have hu_sq : u ^ (2 : ℕ) ≤ t := by
      have hsqrt_ne : Real.sqrt q ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq_pos)
      have hq_ne : q ≠ 0 := ne_of_gt hq_pos
      have hdiv : (inner ℝ g y) ^ (2 : ℕ) / q ≤ t := by
        exact (div_le_iff₀ hq_pos).2
          (by simpa [mul_comm, mul_left_comm, mul_assoc] using hpair_sq)
      have hu_sq_eq : u ^ (2 : ℕ) = (inner ℝ g y) ^ (2 : ℕ) / q := by
        rw [hu]
        field_simp [hq_ne, hsqrt_ne]
        rw [show (Real.sqrt q) ^ (2 : ℕ) = q by exact Real.sq_sqrt hq_pos.le]
        ring_nf
      rw [hu_sq_eq]
      exact hdiv
    have hshift :
        x - x̄₊(H, xBar, g) = y + δ • H.toEuclideanLin g := by
      rw [updatedEllipsoidCenter, hy, hδ, hq]
      simp [sub_eq_add_neg, add_assoc, add_comm, smul_smul]
    rw [mem_affineEllipsoid_iff]
    -- Rewrite the shifted quadratic form into the normalized scalar inequality.
    calc
      inner ℝ (((H₊(H, g))⁻¹).toEuclideanLin (x - x̄₊(H, xBar, g)))
          (x - x̄₊(H, xBar, g))
        =
          inner ℝ (((H₊(H, g))⁻¹).toEuclideanLin (y + δ • H.toEuclideanLin g))
            (y + δ • H.toEuclideanLin g) := by
              rw [hshift]
      _ =
          ((((n : ℝ) ^ (2 : ℕ)) - 1) / ((n : ℝ) ^ (2 : ℕ))) *
            (t + (2 / ((n : ℝ) - 1)) * (u ^ (2 : ℕ) + u) +
              1 / (((n : ℝ) ^ (2 : ℕ)) - 1)) := by
                exact updated_shifted_quadratic_eq H hH g y hg hn q δ u t hq hδ hu ht
      _ ≤ 1 := center_cut_update_scalar_bound (n := n) hn hyE hu_nonpos hu_sq
  · exact updated_affineEllipsoid_volume_le_decayFactor H hH xBar g hg hn

end

end
