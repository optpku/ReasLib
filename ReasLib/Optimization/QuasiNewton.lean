/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Matrix.EuclideanAction
/-!
# Hessian updates for quasi-Newton methods

This module defines the Hessian-form BFGS and Davidon–Fletcher–Powell
updates. It proves their secant equations and preservation of positive
definiteness under positive secant curvature. The Broyden update
interpolates between these matrices and preserves positive definiteness
for interpolation parameters in `[0, 1]`.

The BFGS results also characterize the search direction by the linear
system `B d = -g` when `B` is positive definite. The damped BFGS
construction forms a modified secant vector from a weighted sum of the
original secant vector and a comparison vector.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapters 5 and 12.
-/

public section

universe u

namespace BFGS

/-- The damped BFGS modified secant vector is the weighted sum `α • y + β • c` of
the secant vector `y` and a comparison vector `c`, with independent real weights. -/
@[expose] def modifiedSecantVector {E : Type*} [Add E] [SMul ℝ E]
    (α β : ℝ) (y comparison : E) : E :=
  α • y + β • comparison

/-- The modified secant vector unfolds to the sum of the scaled secant and comparison vectors. -/
@[simp] theorem modifiedSecantVector_eq {E : Type*} [Add E] [SMul ℝ E]
    (α β : ℝ) (y comparison : E) :
    modifiedSecantVector α β y comparison = α • y + β • comparison :=
  rfl

section Update

variable {ι : Type u} [Fintype ι]

/-- The Hessian-form BFGS rank-two update. -/
noncomputable def update (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  B - (dotProduct s (Matrix.mulVec B s))⁻¹ •
      (B * Matrix.vecMulVec s s * B) +
    (dotProduct s y)⁻¹ • Matrix.vecMulVec y y

/-- The explicit rank-two formula for the Hessian-form BFGS update. -/
theorem update_def [DecidableEq ι] (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update B s y =
      B - (dotProduct s (Matrix.mulVec B s))⁻¹ •
          (B * Matrix.vecMulVec s s * B) +
        (dotProduct s y)⁻¹ • Matrix.vecMulVec y y := by
  -- Unfolding exposes exactly the advertised rank-two formula.
  rfl

/-- The Hessian BFGS update adds the secant outer product and subtracts the normalized
Hessian sandwich, with denominators `yᵀs` and `sᵀBs`, respectively. -/
theorem update_eq_rankTwoForm [DecidableEq ι] (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update B s y =
      B + (dotProduct y s)⁻¹ • Matrix.vecMulVec y y -
        (dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B) := by
  rw [update_def, dotProduct_comm s y]
  change B - _ + _ = B + _ - (dotProduct s (Matrix.mulVec B s))⁻¹ • _
  abel

section CoordinateFormulas

variable [DecidableEq ι]

/-- Evaluating the Hessian-side BFGS sandwich on
`s` collapses to the secant scalar times `B s`. -/
private lemma bfgsSandwich_mulVec_secant
    (B : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (B * Matrix.vecMulVec s s * B) s =
      dotProduct s (Matrix.toEuclideanLin B s) • Matrix.toEuclideanLin B s := by
  -- Evaluate both rank-one multiplications before rewriting the remaining scalar with
  -- `dotProduct_mulVec`.
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMulVec_mulVec,
    Matrix.dotProduct_mulVec, dotProduct_comm, Matrix.toLpLin_apply]

/-- The BFGS Hessian update sends `s` to `y` when both `yᵀs` and `sᵀBs` are nonzero. -/
theorem update_secant_of_denoms_ne
    (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι)
    (hys : dotProduct y s ≠ 0) (hBs : dotProduct s (Matrix.toEuclideanLin B s) ≠ 0) :
    Matrix.toEuclideanLin (update B s y) s = y := by
  have hyTerm :
      Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y) s = y := by
    -- The secant rank-one term sends `s` exactly to `y`.
    calc
      Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y) s
          = (dotProduct y s)⁻¹ • Matrix.toEuclideanLin (Matrix.vecMulVec y y) s := by
              simp
      _ = (dotProduct y s)⁻¹ • (dotProduct y s • y) := by
            rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
            simp [Matrix.vecMulVec_mulVec, dotProduct_comm]
      _ = y := by
            simp [hys]
  have hSandwichTerm :
      Matrix.toEuclideanLin
        ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B)) s =
      Matrix.toEuclideanLin B s := by
    -- The Hessian-side correction contributes one copy of `B s`.
    calc
      Matrix.toEuclideanLin
          ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ • (B * Matrix.vecMulVec s s * B)) s
          = (dotProduct s (Matrix.toEuclideanLin B s))⁻¹ •
              Matrix.toEuclideanLin (B * Matrix.vecMulVec s s * B) s := by
                simp
      _ = (dotProduct s (Matrix.toEuclideanLin B s))⁻¹ •
            (dotProduct s (Matrix.toEuclideanLin B s) • Matrix.toEuclideanLin B s) := by
              rw [bfgsSandwich_mulVec_secant]
      _ = Matrix.toEuclideanLin B s := by
            have hcancel :
                (dotProduct s (Matrix.toEuclideanLin B s))⁻¹ *
                    dotProduct s (Matrix.toEuclideanLin B s) = 1 := by
              field_simp [hBs]
            rw [smul_smul, hcancel, one_smul]
  -- Evaluate both correction terms on `s`; the two secant cancellations then telescope.
  calc
    Matrix.toEuclideanLin (update B s y) s
        = Matrix.toEuclideanLin B s +
            Matrix.toEuclideanLin ((dotProduct y s)⁻¹ • Matrix.vecMulVec y y) s -
            Matrix.toEuclideanLin
              ((dotProduct s (Matrix.toEuclideanLin B s))⁻¹ •
                (B * Matrix.vecMulVec s s * B)) s := by
              simp [update_eq_rankTwoForm, sub_eq_add_neg]
    _ = Matrix.toEuclideanLin B s + y - Matrix.toEuclideanLin B s := by
          rw [hyTerm, hSandwichTerm]
    _ = y := by
          abel

/-- If `B` is symmetric, `s = α • d`, and `B d = -g`, then the Hessian sandwich
is the self outer product of `g` scaled by `α²`. -/
private lemma bfgsSearchDirection_sandwich_eq_gradientRankOne
    {B : Matrix ι ι ℝ} {s g d : EuclideanSpace ℝ ι} {α : ℝ}
    (hB : Matrix.IsSymm B) (hsd : s = α • d)
    (hBd : Matrix.toEuclideanLin B d = -g) :
    B * Matrix.vecMulVec s s * B = (α ^ 2) • Matrix.vecMulVec g g := by
  have hBs : Matrix.toEuclideanLin B s = (-α) • g := by
    rw [hsd]
    simpa [smul_neg] using congrArg (fun v : EuclideanSpace ℝ ι ↦ α • v) hBd
  calc
    B * Matrix.vecMulVec s s * B
        = Matrix.vecMulVec (Matrix.toEuclideanLin B s) (Matrix.toEuclideanLin B s) := by
            rw [hB.mul_vecMulVec_self_mul s]
    _ = Matrix.vecMulVec ((-α) • g) ((-α) • g) := by rw [hBs]
    _ = ((-α) * (-α)) • Matrix.vecMulVec g g := by
          ext i j
          simp [Matrix.vecMulVec_apply]
          ring
    _ = (α ^ 2) • Matrix.vecMulVec g g := by
          congr 1
          ring

/-- For symmetric `B` with `s = α • d`, `α ≠ 0`, and `B d = -g`, the Hessian BFGS
update adds normalized self outer products of the gradient `g` and the secant vector `y`. -/
theorem update_eq_searchDirectionForm
    (B : Matrix ι ι ℝ) (s y g d : EuclideanSpace ℝ ι) (α : ℝ)
    (hB : Matrix.IsSymm B) (hsd : s = α • d) (hα : α ≠ 0)
    (hBd : Matrix.toEuclideanLin B d = -g) :
    update B s y =
      B + (dotProduct g d)⁻¹ • Matrix.vecMulVec g g +
        (α * dotProduct y d)⁻¹ • Matrix.vecMulVec y y := by
  have hBs : Matrix.toEuclideanLin B s = (-α) • g := by
    -- Rewrite `B s` through the previous search direction `d`.
    rw [hsd]
    simpa [smul_neg] using congrArg (fun v : EuclideanSpace ℝ ι ↦ α • v) hBd
  have hys : dotProduct y s = α * dotProduct y d := by
    -- Replace `s` with `α d` in the secant denominator.
    rw [hsd]
    simp [dotProduct_smul]
  have hBsDen : dotProduct s (Matrix.toEuclideanLin B s) = -(α ^ 2 * dotProduct g d) := by
    -- The Hessian-side denominator becomes `-α² (gᵀ d)`.
    rw [hsd]
    simp [hBd, dotProduct_smul, dotProduct_comm]
    ring
  rw [update_eq_rankTwoForm, hys, hBsDen,
    bfgsSearchDirection_sandwich_eq_gradientRankOne hB hsd hBd]
  by_cases hgd : dotProduct g d = 0
  · -- If `gᵀ d = 0`, the gradient rank-one term vanishes by totalized inversion.
    simp [hgd]
  · -- Otherwise cancel the nonzero scalars entrywise.
    ext i j
    simp [Matrix.vecMulVec_apply]
    field_simp [hgd, hα]
    ring

end CoordinateFormulas

/-- The BFGS rank-two update acts through the old Hessian image and the two secant vectors. -/
theorem update_toLpLin_apply [DecidableEq ι]
    (B : Matrix ι ι ℝ) (s y z : EuclideanSpace ℝ ι) :
    Matrix.toLpLin 2 2 (update B s y) z =
      Matrix.toLpLin 2 2 B z -
          (dotProduct s.ofLp (Matrix.mulVec B s.ofLp))⁻¹ •
            (inner ℝ (Matrix.toLpLin 2 2 B z) s • Matrix.toLpLin 2 2 B s) +
        (dotProduct s.ofLp y.ofLp)⁻¹ • (inner ℝ z y • y) := by
  have hprod :
      Matrix.mulVec (B * Matrix.vecMulVec s.ofLp s.ofLp * B) z.ofLp =
        (dotProduct s.ofLp (Matrix.mulVec B z.ofLp)) • Matrix.mulVec B s.ofLp := by
    rw [← Matrix.mulVec_mulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
  have hyprod : Matrix.mulVec (Matrix.vecMulVec y.ofLp y.ofLp) z.ofLp =
      (dotProduct y.ofLp z.ofLp) • y.ofLp := by
    rw [Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
  apply WithLp.ofLp_injective 2
  simp only [Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [BFGS.update_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hprod,
    Matrix.smul_mulVec, hyprod]

/-- A positive-definite matrix has a positive quadratic denominator on a nonzero vector. -/
theorem quadraticDenominator_pos [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s : EuclideanSpace ℝ ι} (hs : s ≠ 0) :
    0 < dotProduct s (Matrix.mulVec B s) := by
  -- Transfer nonzeroness through the Euclidean-space coercion, then apply positive definiteness.
  have hs' : s.ofLp ≠ 0 := by
    intro h
    exact hs ((WithLp.ofLp_injective 2) h)
  simpa using hB.dotProduct_mulVec_pos hs'

/-- The BFGS update of a positive-definite matrix satisfies the secant equation
under positive curvature. -/
theorem update_secant [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s y : EuclideanSpace ℝ ι} (hsy : 0 < dotProduct s y) :
    Matrix.mulVec (update B s y) s = (EuclideanSpace.equiv ι ℝ) y := by
  -- Positive curvature makes both rank-two denominators nonzero.
  have hs : s ≠ 0 := by
    intro hs
    subst hs
    simp at hsy
  have hq : 0 < dotProduct s (Matrix.mulVec B s) :=
    quadraticDenominator_pos hB hs
  have hq0 : dotProduct s (Matrix.mulVec B s) ≠ 0 := ne_of_gt hq
  have hry0 : dotProduct s y ≠ 0 := ne_of_gt hsy
  have hprod :
      Matrix.mulVec (B * Matrix.vecMulVec s.ofLp s.ofLp * B) s.ofLp =
        (dotProduct s.ofLp (Matrix.mulVec B s.ofLp)) • (Matrix.mulVec B s.ofLp) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
  have hyprod : Matrix.mulVec (Matrix.vecMulVec y.ofLp y.ofLp) s.ofLp =
      (dotProduct s.ofLp y.ofLp) • y.ofLp := by
    rw [Matrix.vecMulVec_mulVec]
    simp only [dotProduct_comm, op_smul_eq_smul]
  rw [update, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    hprod, Matrix.smul_mulVec, hyprod]
  simp only [smul_smul]
  rw [inv_mul_cancel₀ hq0, inv_mul_cancel₀ hry0]
  simp
  simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]

/-- The BFGS update preserves positive definiteness under positive curvature. -/
theorem update_posDef [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s y : EuclideanSpace ℝ ι} (hsy : 0 < dotProduct s y) :
    (update B s y).PosDef := by
  -- Normalize the updated quadratic form as a positive residual term plus a positive square.
  have hsE : s ≠ 0 := by
    intro hs
    subst hs
    simp at hsy
  have hs : s.ofLp ≠ 0 := by
    intro h
    exact hsE ((WithLp.ofLp_injective 2) h)
  have hq : 0 < dotProduct s (Matrix.mulVec B s) := quadraticDenominator_pos hB hsE
  have hq0 : dotProduct s (Matrix.mulVec B s) ≠ 0 := ne_of_gt hq
  have hq0' : dotProduct (Matrix.mulVec B s.ofLp) s.ofLp ≠ 0 := by
    rw [dotProduct_comm]
    exact hq0
  have hry0 : dotProduct s y ≠ 0 := ne_of_gt hsy
  have hBs : (B * Matrix.vecMulVec s s * B).IsHermitian := by
    have hV : (Matrix.vecMulVec s s).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      simp [Matrix.vecMulVec, mul_comm]
    simpa only [hB.1.eq] using
      (Matrix.isHermitian_mul_mul_conjTranspose (A := Matrix.vecMulVec s s) B hV)
  have hY : (Matrix.vecMulVec y y).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    simp [Matrix.vecMulVec, mul_comm]
  have hscalarSelfAdjoint (a : ℝ) : IsSelfAdjoint a := by
    rw [isSelfAdjoint_iff, star_trivial]
  have hHerm : (update B s y).IsHermitian := by
    rw [update]
    exact hB.1.sub (hBs.smul (hscalarSelfAdjoint _))
      |>.add (hY.smul (hscalarSelfAdjoint _))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
  intro v hv
  have hBt : Matrix.transpose B = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.1.eq
  have hsymm (u w : ι → ℝ) :
      dotProduct u (Matrix.mulVec B w) = dotProduct w (Matrix.mulVec B u) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt, dotProduct_comm]
  have hcross (w : ι → ℝ) :
      dotProduct s.ofLp (Matrix.mulVec B w) = dotProduct (Matrix.mulVec B s.ofLp) w := by
    rw [hsymm, dotProduct_comm]
  let q : ℝ := dotProduct s.ofLp (Matrix.mulVec B s.ofLp)
  let r : ℝ := dotProduct s.ofLp y.ofLp
  let a : ℝ := dotProduct (Matrix.mulVec B s.ofLp) v / q
  have hprodV :
      Matrix.mulVec (B * Matrix.vecMulVec s.ofLp s.ofLp * B) v =
        (dotProduct s.ofLp (Matrix.mulVec B v)) • (Matrix.mulVec B s.ofLp) := by
    rw [← Matrix.mulVec_mulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
  have hyprodV : Matrix.mulVec (Matrix.vecMulVec y.ofLp y.ofLp) v =
      (dotProduct y.ofLp v) • y.ofLp := by
    rw [Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul]
  have hquad (z : ι → ℝ) (c : ℝ) :
      dotProduct (z - c • s.ofLp) (Matrix.mulVec B (z - c • s.ofLp)) =
        dotProduct z (Matrix.mulVec B z) - c * dotProduct z (Matrix.mulVec B s.ofLp) -
          c * dotProduct s.ofLp (Matrix.mulVec B z) +
            c ^ 2 * dotProduct s.ofLp (Matrix.mulVec B s.ofLp) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    simp [dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  have hform :
      dotProduct v (Matrix.mulVec (update B s y) v) =
        dotProduct (v - a • s.ofLp) (Matrix.mulVec B (v - a • s.ofLp)) +
          (dotProduct y.ofLp v) ^ 2 / r := by
    dsimp [q, r, a]
    rw [update, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      hprodV, Matrix.smul_mulVec, hyprodV]
    rw [hquad]
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_smul, smul_eq_mul]
    simp_rw [hcross]
    rw [dotProduct_comm v y.ofLp]
    field_simp [hq0, hq0', hry0]
    ring
  have hformpos : 0 < dotProduct v (Matrix.mulVec (update B s y) v) := by
    rw [hform]
    by_cases hres : v - a • s.ofLp = 0
    · by_cases hyv : dotProduct y.ofLp v ≠ 0
      · have hsquare : 0 < (dotProduct y.ofLp v) ^ 2 / dotProduct s.ofLp y.ofLp :=
          div_pos (sq_pos_of_ne_zero hyv) hsy
        rw [hres, Matrix.mulVec_zero, dotProduct_zero, zero_add]
        exact hsquare
      · exfalso
        have hva : v = a • s.ofLp := sub_eq_zero.mp hres
        have hmul : a * dotProduct y.ofLp s.ofLp = 0 := by
          calc
            a * dotProduct y.ofLp s.ofLp = dotProduct y.ofLp (a • s.ofLp) := by
              simp [dotProduct_smul, smul_eq_mul]
            _ = dotProduct y.ofLp v := by rw [← hva]
            _ = 0 := by exact not_ne_iff.mp hyv
        have hys : dotProduct y.ofLp s.ofLp ≠ 0 := by
          simpa only [dotProduct_comm] using hry0
        have ha : a = 0 := (mul_eq_zero.mp hmul).resolve_right hys
        apply hv
        rw [hva, ha, zero_smul]
    · have hres' : v - a • s.ofLp ≠ 0 := hres
      have hstrict : 0 < dotProduct (v - a • s.ofLp)
          (Matrix.mulVec B (v - a • s.ofLp)) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_pos hres'
      have hnonneg : 0 ≤ (dotProduct y.ofLp v) ^ 2 / dotProduct s.ofLp y.ofLp :=
        div_nonneg (sq_nonneg _) (le_of_lt hsy)
      nlinarith
  simpa only [star_trivial] using hformpos

/-- Simultaneously scaling both secant vectors by a nonzero scalar leaves the BFGS
rank-two update unchanged. -/
theorem update_smul {c : ℝ} (hc : c ≠ 0) (B : Matrix ι ι ℝ)
    (s y : EuclideanSpace ℝ ι) :
    update B (c • s) (c • y) = update B s y := by
  -- Bilinearity contributes the same factor `c ^ 2` to each denominator and numerator.
  classical
  have hquadratic : dotProduct (c • s.ofLp) (Matrix.mulVec B (c • s.ofLp)) =
      c ^ 2 * dotProduct s.ofLp (Matrix.mulVec B s.ofLp) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  have hsecant : dotProduct (c • s.ofLp) (c • y.ofLp) =
      c ^ 2 * dotProduct s.ofLp y.ofLp := by
    rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  have hstepRank : Matrix.vecMulVec (c • s.ofLp) (c • s.ofLp) =
      c ^ 2 • Matrix.vecMulVec s.ofLp s.ofLp := by
    rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
    congr 1
    ring
  have hgradientRank : Matrix.vecMulVec (c • y.ofLp) (c • y.ofLp) =
      c ^ 2 • Matrix.vecMulVec y.ofLp y.ofLp := by
    rw [Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul]
    congr 1
    ring
  have hcancel (a : ℝ) (M : Matrix ι ι ℝ) :
      (c ^ 2 * a)⁻¹ • (c ^ 2 • M) = a⁻¹ • M := by
    rw [mul_inv_rev, smul_smul, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero 2 hc), mul_one]
  rw [update_def, update_def]
  simp only [WithLp.ofLp_smul]
  -- Inverting the scalar product cancels that nonzero quadratic factor independently
  -- of whether either secant denominator itself vanishes.
  rw [hquadratic, hsecant, hstepRank, hgradientRank, Matrix.mul_smul,
    Matrix.smul_mul, hcancel, hcancel]

end Update

section SearchDirection

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The inverse-Hessian solve defining the BFGS search direction. -/
noncomputable def searchDirection (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm
    (-(Matrix.mulVec B⁻¹ ((EuclideanSpace.equiv ι ℝ) g)))

/-- The BFGS search direction is the negative inverse-matrix-vector product. -/
theorem searchDirection_def (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    searchDirection B g =
      (EuclideanSpace.equiv ι ℝ).symm
        (-(Matrix.mulVec B⁻¹ ((EuclideanSpace.equiv ι ℝ) g))) := by
  -- Unfolding once exposes the canonical inverse-Hessian representation.
  rfl

/-- A positive-definite Hessian approximation sends its BFGS direction to `-g`. -/
theorem searchDirection_spec {B : Matrix ι ι ℝ} (hB : B.PosDef)
    (g : EuclideanSpace ℝ ι) :
    Matrix.mulVec B ((EuclideanSpace.equiv ι ℝ) (searchDirection B g)) =
      -(EuclideanSpace.equiv ι ℝ) g := by
  -- Positive definiteness makes the total matrix inverse a right inverse.
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  have hinv : Matrix.mulVec B (Matrix.mulVec B⁻¹ g.ofLp) = g.ofLp := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hdet, Matrix.one_mulVec]
  simpa only [searchDirection, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.equiv,
    PiLp.coe_continuousLinearEquiv, Matrix.mulVec_neg] using congrArg Neg.neg hinv

/-- A positive-definite matrix equation `C s = -a g` identifies `s` as `a` times
the search direction for `g`. -/
theorem eq_smul_searchDirection_of_mulVec_eq_neg_smul
    {C : Matrix ι ι ℝ} (hC : C.PosDef) {s g : EuclideanSpace ℝ ι} {a : ℝ}
    (hCs : Matrix.mulVec C s.ofLp = -(a • g).ofLp) :
    s = a • BFGS.searchDirection C g := by
  -- Apply the injective positive-definite matrix to both sides and use the solve equation.
  apply WithLp.ofLp_injective 2
  apply Matrix.mulVec_injective_of_isUnit hC.isUnit
  have hDirectionSpec : Matrix.mulVec C (BFGS.searchDirection C g).ofLp = -g.ofLp :=
    searchDirection_spec hC g
  rw [hCs]
  simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, hDirectionSpec, smul_neg]

/-- Scaling the gradient by a real scalar scales the associated BFGS search
direction by the same scalar. -/
theorem searchDirection_smul
    (B : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) (c : ℝ) :
    searchDirection B (c • g) = c • searchDirection B g := by
  -- Move the scalar through each linear operation in the search direction.
  simp only [searchDirection_def, map_smul, Matrix.mulVec_smul]
  rw [← smul_neg, map_smul]

end SearchDirection

end BFGS

namespace DFP

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The Hessian-form Davidon--Fletcher--Powell rank-two update. -/
noncomputable def update (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  (1 - (dotProduct y s)⁻¹ • Matrix.vecMulVec y s) * B *
      (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) +
    (dotProduct y s)⁻¹ • Matrix.vecMulVec y y

/-- The explicit product formula for the Hessian-form DFP update. -/
theorem update_def (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update B s y =
      (1 - (dotProduct y s)⁻¹ • Matrix.vecMulVec y s) * B *
          (1 - (dotProduct s y)⁻¹ • Matrix.vecMulVec s y) +
        (dotProduct y s)⁻¹ • Matrix.vecMulVec y y := by
  -- Unfolding exposes exactly the advertised projection formula.
  rfl

/-- The DFP update satisfies the secant equation under positive curvature. -/
theorem update_secant (B : Matrix ι ι ℝ) {s y : EuclideanSpace ℝ ι}
    (hsy : 0 < dotProduct s y) :
    Matrix.mulVec (update B s y) s = (EuclideanSpace.equiv ι ℝ) y := by
  -- The right projection kills `s`, while the rank-one correction sends it to `y`.
  have hr : dotProduct s y ≠ 0 := ne_of_gt hsy
  have hright : Matrix.mulVec
      (1 - (dotProduct s.ofLp y.ofLp)⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp) s.ofLp = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec]
    simp [dotProduct_comm, hr]
  have hprod : Matrix.mulVec
      ((1 - (dotProduct y.ofLp s.ofLp)⁻¹ • Matrix.vecMulVec y.ofLp s.ofLp) * B *
        (1 - (dotProduct s.ofLp y.ofLp)⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp)) s.ofLp = 0 := by
    rw [← Matrix.mulVec_mulVec, hright, Matrix.mulVec_zero]
  have hyprod : Matrix.mulVec (Matrix.vecMulVec y.ofLp y.ofLp) s.ofLp =
      (dotProduct s.ofLp y.ofLp) • y.ofLp := by
    rw [Matrix.vecMulVec_mulVec]
    simp only [dotProduct_comm, op_smul_eq_smul]
  rw [update, Matrix.add_mulVec, hprod, Matrix.smul_mulVec, hyprod]
  simp only [smul_smul]
  rw [dotProduct_comm y.ofLp s.ofLp]
  rw [inv_mul_cancel₀ hr]
  simp only [one_smul, zero_add]
  simp only [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv]

/-- The DFP update preserves positive definiteness under positive curvature. -/
theorem update_posDef {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s y : EuclideanSpace ℝ ι} (hsy : 0 < dotProduct s y) :
    (update B s y).PosDef := by
  -- Write the projection part as `PᴴBP` and the correction as a positive rank-one matrix.
  let P : Matrix ι ι ℝ :=
    1 - (dotProduct s.ofLp y.ofLp)⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp
  have hP : P =
      1 - (dotProduct s.ofLp y.ofLp)⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp := rfl
  have hcurv' : 0 < dotProduct y.ofLp s.ofLp := by
    simpa only [dotProduct_comm] using hsy
  have hproj :
      1 - (dotProduct y.ofLp s.ofLp)⁻¹ • Matrix.vecMulVec y.ofLp s.ofLp =
        Matrix.conjTranspose P := by
    dsimp [P]
    ext i j
    simp [Matrix.one_apply, Matrix.vecMulVec, dotProduct_comm, mul_comm, eq_comm]
  have hprojection : (Matrix.conjTranspose P * B * P).PosSemidef :=
    hB.posSemidef.conjTranspose_mul_mul_same P
  have hrankHermitian :
      ((dotProduct y.ofLp s.ofLp)⁻¹ •
        Matrix.vecMulVec y.ofLp y.ofLp).IsHermitian := by
    have hy : (Matrix.vecMulVec y.ofLp y.ofLp).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext i j
      simp [Matrix.vecMulVec, mul_comm]
    have hc : IsSelfAdjoint (dotProduct y.ofLp s.ofLp)⁻¹ := by
      rw [isSelfAdjoint_iff, star_trivial]
    exact hy.smul hc
  have hrankForm (v : ι → ℝ) : dotProduct v
      (Matrix.mulVec ((dotProduct y.ofLp s.ofLp)⁻¹ •
        Matrix.vecMulVec y.ofLp y.ofLp) v) =
        (dotProduct y.ofLp s.ofLp)⁻¹ * (dotProduct y.ofLp v) ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul, smul_smul, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm v y.ofLp]
    ring
  have hprojectionForm (v : ι → ℝ) :
      dotProduct v (Matrix.mulVec (Matrix.conjTranspose P * B * P) v) =
        dotProduct (Matrix.mulVec P v) (Matrix.mulVec B (Matrix.mulVec P v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose]
    simp only [star_trivial]
  rw [update, ← hP, hproj]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (hprojection.isHermitian.add hrankHermitian) ?_
  intro v hv
  rw [Matrix.add_mulVec, dotProduct_add]
  -- If the projected vector survives, the conjugated `B` term is already strictly positive.
  by_cases hPv : Matrix.mulVec P v = 0
  · have hyv : dotProduct y.ofLp v ≠ 0 := by
      intro hyv
      apply hv
      dsimp [P] at hPv
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.vecMulVec_mulVec] at hPv
      simpa only [op_smul_eq_smul, hyv, zero_smul, smul_zero, sub_zero] using hPv
    have hprojectionNonneg :
        0 ≤ dotProduct v (Matrix.mulVec (Matrix.conjTranspose P * B * P) v) := by
      simpa only [star_trivial] using hprojection.dotProduct_mulVec_nonneg v
    have hrankPos : 0 < dotProduct v
        (Matrix.mulVec ((dotProduct y.ofLp s.ofLp)⁻¹ •
          Matrix.vecMulVec y.ofLp y.ofLp) v) := by
      rw [hrankForm]
      exact mul_pos (inv_pos.mpr hcurv') (sq_pos_of_ne_zero hyv)
    exact add_pos_of_nonneg_of_pos hprojectionNonneg hrankPos
  · have hprojectionPos :
        0 < dotProduct v (Matrix.mulVec (Matrix.conjTranspose P * B * P) v) := by
      rw [hprojectionForm]
      simpa only [star_trivial] using hB.dotProduct_mulVec_pos hPv
    have hrankNonneg : 0 ≤ dotProduct v
        (Matrix.mulVec ((dotProduct y.ofLp s.ofLp)⁻¹ •
          Matrix.vecMulVec y.ofLp y.ofLp) v) := by
      rw [hrankForm]
      exact mul_nonneg (le_of_lt (inv_pos.mpr hcurv')) (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg hprojectionPos hrankNonneg

end

end DFP

namespace Broyden

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The affine Broyden interpolation between the BFGS and DFP Hessian updates,
convex for parameters in `[0, 1]`. -/
noncomputable def update (φ : ℝ) (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  (1 - φ) • BFGS.update B s y + φ • DFP.update B s y

/-- The explicit affine-interpolation formula for the convex Broyden update. -/
theorem update_def (φ : ℝ) (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update φ B s y = (1 - φ) • BFGS.update B s y + φ • DFP.update B s y := by
  -- Unfolding exposes the affine interpolation.
  rfl

/-- At parameter zero, the Broyden update is the BFGS update. -/
theorem update_zero (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update 0 B s y = BFGS.update B s y := by
  -- At the left endpoint, scalar simplification removes the DFP summand.
  simp [update]

/-- At parameter one, the Broyden update is the DFP update. -/
theorem update_one (B : Matrix ι ι ℝ) (s y : EuclideanSpace ℝ ι) :
    update 1 B s y = DFP.update B s y := by
  -- At the right endpoint, scalar simplification removes the BFGS summand.
  simp [update]

/-- Every convex Broyden update is positive definite under positive curvature. -/
theorem update_posDef {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) 1)
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {s y : EuclideanSpace ℝ ι}
    (hsy : 0 < dotProduct s y) : (update φ B s y).PosDef := by
  -- Handle the endpoints directly; in the interior both weighted endpoint forms are positive.
  rcases hφ with ⟨hφ0, hφ1⟩
  by_cases hzero : φ = 0
  · subst φ
    rw [update_zero]
    exact BFGS.update_posDef hB hsy
  by_cases hone : φ = 1
  · subst φ
    rw [update_one]
    exact DFP.update_posDef hB hsy
  have hφpos : 0 < φ := lt_of_le_of_ne hφ0 (Ne.symm hzero)
  have honeSubPos : 0 < 1 - φ := sub_pos.mpr (lt_of_le_of_ne hφ1 hone)
  have hBFGS := BFGS.update_posDef hB hsy
  have hDFP := DFP.update_posDef hB hsy
  have hleftSelfAdjoint : IsSelfAdjoint (1 - φ) := by
    rw [isSelfAdjoint_iff, star_trivial]
  have hrightSelfAdjoint : IsSelfAdjoint φ := by
    rw [isSelfAdjoint_iff, star_trivial]
  rw [update_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((hBFGS.isHermitian.smul hleftSelfAdjoint).add
      (hDFP.isHermitian.smul hrightSelfAdjoint)) ?_
  intro v hv
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul]
  have hBFGSPos : 0 < dotProduct v (Matrix.mulVec (BFGS.update B s y) v) := by
    simpa only [star_trivial] using hBFGS.dotProduct_mulVec_pos hv
  have hDFPPos : 0 < dotProduct v (Matrix.mulVec (DFP.update B s y) v) := by
    simpa only [star_trivial] using hDFP.dotProduct_mulVec_pos hv
  exact add_pos (mul_pos honeSubPos hBFGSPos) (mul_pos hφpos hDFPPos)

end

end Broyden
