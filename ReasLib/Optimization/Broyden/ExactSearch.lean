/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Broyden updates under exact line search

When the new gradient is orthogonal to the displacement and the curvature
is positive, the Hessian-form Broyden update differs from BFGS by a
rank-one matrix in the new gradient direction. Under the same search
orthogonality, a rank-one perturbation in the old gradient direction
cancels from the BFGS update. For a prescribed point sequence, the
module defines the Broyden matrix sequence and the scalar recurrence
for the Dixon correction coefficient.
-/

public section

namespace Broyden

/-- Under exact-search orthogonality, a convex-Broyden update is the BFGS update
plus an explicit rank-one correction in the new gradient. -/
theorem update_eq_bfgs_add_rankOne
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : C.PosDef)
    {s g y : EuclideanSpace ℝ ι} {a φ : ℝ}
    (hCs : Matrix.mulVec C s.ofLp = -(a • g).ofLp)
    (horth : dotProduct s.ofLp (g + y).ofLp = 0)
    (hcurv : 0 < dotProduct s.ofLp y.ofLp) :
    Broyden.update φ C s y = BFGS.update C s y +
      (φ * a / dotProduct s.ofLp y.ofLp) •
        Matrix.vecMulVec (g + y).ofLp (g + y).ofLp := by
  -- Normalize all matrix products through `C *ᵥ s` before scalar field algebra.
  let r : ℝ := dotProduct s.ofLp y.ofLp
  have hr : 0 < r := by simpa only [r] using hcurv
  have hr0 : r ≠ 0 := hr.ne'
  have hs : s ≠ 0 := by
    intro hs
    rw [hs, WithLp.ofLp_zero, zero_dotProduct] at hcurv
    exact (lt_irrefl 0) hcurv
  have hqPos := BFGS.quadraticDenominator_pos hC hs
  have hCt : Matrix.transpose C = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.1.eq
  have hrow : Matrix.vecMul s.ofLp C = -(a • g).ofLp := by
    rw [← Matrix.mulVec_transpose, hCt]
    exact hCs
  have hrEq : r = -dotProduct s.ofLp g.ofLp := by
    have horth' : dotProduct s.ofLp g.ofLp + dotProduct s.ofLp y.ofLp = 0 := by
      simpa only [WithLp.ofLp_add, dotProduct_add] using horth
    dsimp only [r]
    linarith
  have hq : dotProduct s.ofLp (Matrix.mulVec C s.ofLp) = a * r := by
    rw [hCs]
    simp only [WithLp.ofLp_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul, hrEq]
    ring
  have ha : a ≠ 0 := by
    intro ha
    rw [hq, ha, zero_mul] at hqPos
    exact (lt_irrefl 0) hqPos
  have hquadratic : C * Matrix.vecMulVec s.ofLp s.ofLp * C =
      (a ^ 2) • Matrix.vecMulVec g.ofLp g.ofLp := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hCs, hrow]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.neg_apply, Pi.smul_apply,
      WithLp.ofLp_smul, smul_eq_mul]
    ring
  have hright : C * Matrix.vecMulVec s.ofLp y.ofLp =
      (-a) • Matrix.vecMulVec g.ofLp y.ofLp := by
    rw [Matrix.mul_vecMulVec, hCs]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_smul]
    ring
  have hleft : Matrix.vecMulVec y.ofLp s.ofLp * C =
      (-a) • Matrix.vecMulVec y.ofLp g.ofLp := by
    rw [Matrix.vecMulVec_mul, hrow]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.neg_apply, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_smul]
    ring
  have hcross : Matrix.vecMulVec y.ofLp s.ofLp * C *
      Matrix.vecMulVec s.ofLp y.ofLp =
        (a * r) • Matrix.vecMulVec y.ofLp y.ofLp := by
    rw [hleft, Matrix.smul_mul, Matrix.vecMulVec_mul_vecMulVec]
    have hgDot : dotProduct g.ofLp s.ofLp = -r := by
      rw [dotProduct_comm]
      linarith [hrEq]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      hgDot, Matrix.vecMulVec_smul]
    ring
  have hprojection :
      (1 - r⁻¹ • Matrix.vecMulVec y.ofLp s.ofLp) * C *
          (1 - r⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp) =
        C + (a / r) • (Matrix.vecMulVec g.ofLp y.ofLp +
          Matrix.vecMulVec y.ofLp g.ofLp + Matrix.vecMulVec y.ofLp y.ofLp) := by
    calc
      (1 - r⁻¹ • Matrix.vecMulVec y.ofLp s.ofLp) * C *
          (1 - r⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp) =
          (C - r⁻¹ • (Matrix.vecMulVec y.ofLp s.ofLp * C)) *
            (1 - r⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp) := by
        rw [sub_mul, one_mul, Matrix.smul_mul]
      _ = C - r⁻¹ • (Matrix.vecMulVec y.ofLp s.ofLp * C) -
          r⁻¹ • (C * Matrix.vecMulVec s.ofLp y.ofLp -
            r⁻¹ • (Matrix.vecMulVec y.ofLp s.ofLp * C *
              Matrix.vecMulVec s.ofLp y.ofLp)) := by
        rw [mul_sub, mul_one, Matrix.mul_smul, sub_mul, Matrix.smul_mul]
      _ = C + (a / r) • (Matrix.vecMulVec g.ofLp y.ofLp +
          Matrix.vecMulVec y.ofLp g.ofLp + Matrix.vecMulVec y.ofLp y.ofLp) := by
        rw [hcross, hleft, hright]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hr0]
        ring
  have hNewGradient : Matrix.vecMulVec (g + y).ofLp (g + y).ofLp =
      Matrix.vecMulVec g.ofLp g.ofLp + Matrix.vecMulVec g.ofLp y.ofLp +
        Matrix.vecMulVec y.ofLp g.ofLp + Matrix.vecMulVec y.ofLp y.ofLp := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.add_apply, WithLp.ofLp_add, Pi.add_apply]
    ring
  have hys : dotProduct y.ofLp s.ofLp = r := by
    rw [dotProduct_comm]
  have hsy : dotProduct s.ofLp y.ofLp = r := rfl
  rw [Broyden.update_def, DFP.update_def, BFGS.update_def]
  rw [hys, hsy, hprojection, hq, hquadratic]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]
  have hNewGradientEntry := congrFun₂ hNewGradient i j
  simp only [Matrix.add_apply] at hNewGradientEntry
  simp only [smul_eq_mul]
  rw [hNewGradientEntry]
  field_simp [hr0, ha]
  ring

/-- A gradient-rank-one perturbation sends an exact-search displacement to the
correspondingly rescaled negative gradient. -/
theorem add_gradientRankOne_mulVec
    {ι : Type*} [Fintype ι]
    (B : Matrix ι ι ℝ) {s g y : EuclideanSpace ℝ ι} {a τ : ℝ}
    (hBs : Matrix.mulVec B s.ofLp = -(a • g).ofLp)
    (horth : dotProduct s.ofLp (g + y).ofLp = 0) :
    Matrix.mulVec (B + τ • Matrix.vecMulVec g.ofLp g.ofLp) s.ofLp =
      -((a + τ * dotProduct s.ofLp y.ofLp) • g).ofLp := by
  -- Orthogonality says `g ⬝ s = -(s ⬝ y)`, which determines the rank-one action.
  have hgDot : dotProduct g.ofLp s.ofLp = -dotProduct s.ofLp y.ofLp := by
    have hsum : dotProduct s.ofLp g.ofLp + dotProduct s.ofLp y.ofLp = 0 := by
      simpa only [WithLp.ofLp_add, dotProduct_add] using horth
    rw [dotProduct_comm]
    linarith
  rw [Matrix.add_mulVec, hBs, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, WithLp.ofLp_smul,
    smul_eq_mul, hgDot, op_smul_eq_smul, smul_smul]
  ring

/-- The convex-Broyden matrices obtained by updating along a prescribed point sequence. -/
noncomputable def matricesAlong
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → ℝ)
    (φ : ℕ → ℝ) (B₀ : Matrix ι ι ℝ)
    (z : ℕ → EuclideanSpace ℝ ι) : ℕ → Matrix ι ι ℝ :=
  fun k ↦ Nat.rec B₀ (fun j C ↦ Broyden.update (φ j) C
    (z (j + 1) - z j) (gradient F (z (j + 1)) - gradient F (z j))) k

/-- The prescribed Broyden matrix sequence starts at its supplied initial matrix. -/
theorem matricesAlong_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → ℝ) (φ : ℕ → ℝ)
    (B₀ : Matrix ι ι ℝ) (z : ℕ → EuclideanSpace ℝ ι) :
    matricesAlong F φ B₀ z 0 = B₀ := by
  -- This is the zero equation of the defining natural-number recursion.
  rfl

/-- Successive prescribed Broyden matrices satisfy the convex-Broyden update law. -/
theorem matricesAlong_succ
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → ℝ) (φ : ℕ → ℝ)
    (B₀ : Matrix ι ι ℝ) (z : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    matricesAlong F φ B₀ z (k + 1) =
      Broyden.update (φ k) (matricesAlong F φ B₀ z k)
        (z (k + 1) - z k) (gradient F (z (k + 1)) - gradient F (z k)) := by
  -- This is the successor equation of the defining natural-number recursion.
  rfl

/-- The Dixon rank-one coefficient propagated by convex-Broyden updates along prescribed
points with BFGS step lengths `α`. -/
noncomputable def dixonCoefficientAlong
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (φ α : ℕ → ℝ)
    (z : ℕ → EuclideanSpace ℝ ι) : ℕ → ℝ :=
  fun k ↦ Nat.rec 0 (fun j τ ↦ φ j *
    (α j + τ * dotProduct (z (j + 1) - z j).ofLp
      (gradient F (z (j + 1)) - gradient F (z j)).ofLp) /
    dotProduct (z (j + 1) - z j).ofLp
      (gradient F (z (j + 1)) - gradient F (z j)).ofLp) k

/-- The initial Dixon rank-one coefficient is zero. -/
theorem dixonCoefficientAlong_zero
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (φ α : ℕ → ℝ)
    (z : ℕ → EuclideanSpace ℝ ι) :
    dixonCoefficientAlong F φ α z 0 = 0 := by
  -- This is the zero equation of the coefficient recursion.
  rfl

/-- The Dixon rank-one coefficient obeys the scalar recurrence forced by the
convex-Broyden update. -/
theorem dixonCoefficientAlong_succ
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (φ α : ℕ → ℝ)
    (z : ℕ → EuclideanSpace ℝ ι) (k : ℕ) :
    dixonCoefficientAlong F φ α z (k + 1) = φ k *
      (α k + dixonCoefficientAlong F φ α z k *
        dotProduct (z (k + 1) - z k).ofLp
          (gradient F (z (k + 1)) - gradient F (z k)).ofLp) /
      dotProduct (z (k + 1) - z k).ofLp
        (gradient F (z (k + 1)) - gradient F (z k)).ofLp := by
  -- This is the successor equation of the coefficient recursion.
  rfl

end Broyden

namespace BFGS

/-- A gradient-rank-one perturbation cancels from the BFGS update under exact-search
orthogonality. -/
theorem update_add_gradientRankOne
    {ι : Type*} [Fintype ι]
    {B C : Matrix ι ι ℝ} (hB : B.PosDef) (hC : C.PosDef)
    {s g y : EuclideanSpace ℝ ι} {a τ : ℝ}
    (ha : 0 < a) (hτ : 0 ≤ τ)
    (hCeq : C = B + τ • Matrix.vecMulVec g.ofLp g.ofLp)
    (hBs : Matrix.mulVec B s.ofLp = -(a • g).ofLp)
    (horth : dotProduct s.ofLp (g + y).ofLp = 0)
    (hcurv : 0 < dotProduct s.ofLp y.ofLp) :
    BFGS.update C s y = BFGS.update B s y := by
  -- Normalize both rank-two corrections to scalar multiples of `g gᵀ`.
  classical
  let r : ℝ := dotProduct s.ofLp y.ofLp
  let aC : ℝ := a + τ * r
  have hr : 0 < r := by simpa only [r] using hcurv
  have haC : 0 < aC := by
    dsimp only [aC]
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg hτ hr.le)
  have hCs : Matrix.mulVec C s.ofLp = -(aC • g).ofLp := by
    rw [hCeq]
    exact Broyden.add_gradientRankOne_mulVec B hBs horth
  have hBt : Matrix.transpose B = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.1.eq
  have hCt : Matrix.transpose C = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.1.eq
  have hBrow : Matrix.vecMul s.ofLp B = -(a • g).ofLp := by
    rw [← Matrix.mulVec_transpose, hBt]
    exact hBs
  have hCrow : Matrix.vecMul s.ofLp C = -(aC • g).ofLp := by
    rw [← Matrix.mulVec_transpose, hCt]
    exact hCs
  have hqB : dotProduct s.ofLp (Matrix.mulVec B s.ofLp) = a * r := by
    have hgDot : dotProduct s.ofLp g.ofLp = -r := by
      have hsum : dotProduct s.ofLp g.ofLp + dotProduct s.ofLp y.ofLp = 0 := by
        simpa only [WithLp.ofLp_add, dotProduct_add] using horth
      linarith
    rw [hBs]
    simp only [WithLp.ofLp_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      hgDot]
    ring
  have hqC : dotProduct s.ofLp (Matrix.mulVec C s.ofLp) = aC * r := by
    have hgDot : dotProduct s.ofLp g.ofLp = -r := by
      have hsum : dotProduct s.ofLp g.ofLp + dotProduct s.ofLp y.ofLp = 0 := by
        simpa only [WithLp.ofLp_add, dotProduct_add] using horth
      linarith
    rw [hCs]
    simp only [WithLp.ofLp_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      hgDot]
    ring
  have hquadraticB : B * Matrix.vecMulVec s.ofLp s.ofLp * B =
      (a ^ 2) • Matrix.vecMulVec g.ofLp g.ofLp := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hBs, hBrow]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.neg_apply, Pi.smul_apply,
      WithLp.ofLp_smul, smul_eq_mul]
    ring
  have hquadraticC : C * Matrix.vecMulVec s.ofLp s.ofLp * C =
      (aC ^ 2) • Matrix.vecMulVec g.ofLp g.ofLp := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hCs, hCrow]
    ext i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.neg_apply, Pi.smul_apply,
      WithLp.ofLp_smul, smul_eq_mul]
    ring
  have hr0 : r ≠ 0 := hr.ne'
  rw [BFGS.update_def, BFGS.update_def, hqB, hqC, hquadraticB, hquadraticC, hCeq]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [ha.ne', haC.ne', hr0]
  dsimp only [aC]
  ring

end BFGS
