/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral filter for Landweber iteration

The zero-start iteration for a square real matrix `K` applies
`I - τ KᵀK` and adds `τ Kᵀd` at each step. The iterates admit
both a finite matrix-power sum and a singular-value formula with
coefficient `(1 - (1 - τ s²)^v) / s` in a singular direction.

For `τ = 1 / Knorm²` and `0 < s ≤ Knorm`, the scalar filter tends
to one and its quotient by `s` is bounded by `√v / Knorm`.
-/

public section

noncomputable section

open scoped Matrix Topology

namespace Landweber

open Filter

/-- The Landweber scalar filter at step size `τ`, iteration index `v`, and spectral
argument `lam` is `1 - (1 - τ * lam) ^ v`. -/
@[expose] def scalarFilter (τ : ℝ) (v : ℕ) (lam : ℝ) : ℝ :=
  1 - (1 - τ * lam) ^ v

/-- The Landweber scalar filter evaluates to one minus the `v`th power of
`1 - τ * lam`. -/
theorem scalarFilter_eq (τ : ℝ) (v : ℕ) (lam : ℝ) :
    scalarFilter τ v lam = 1 - (1 - τ * lam) ^ v := by
  rfl

/-- For `0 < s ≤ Knorm`, the geometric base `1 - s ^ 2 / Knorm ^ 2` lies in `[0, 1)`. -/
lemma one_sub_sq_div_sq_nonneg_lt_one
    {Knorm s : ℝ}
    (hs : 0 < s) (hsK : s ≤ Knorm) :
    0 ≤ 1 - s ^ 2 / Knorm ^ 2 ∧ 1 - s ^ 2 / Knorm ^ 2 < 1 := by
  -- The squared ratio lies in `(0, 1]`.
  have hKnorm : 0 < Knorm := hs.trans_le hsK
  have hKsq : 0 < Knorm ^ 2 := pow_pos hKnorm 2
  have hratio_le : s ^ 2 / Knorm ^ 2 ≤ 1 := (div_le_iff₀ hKsq).2 (by
    rw [one_mul]
    exact pow_le_pow_left₀ hs.le hsK 2)
  exact ⟨sub_nonneg.mpr hratio_le, sub_lt_self _ (div_pos (pow_pos hs 2) hKsq)⟩

/-- At step size `1 / Knorm ^ 2`, the Landweber scalar filter at `s ^ 2` tends to
`1` as the iteration index tends to infinity, for `0 < s ≤ Knorm`. -/
theorem tendsto_scalarFilter_sq
    {Knorm s : ℝ}
    (hs : 0 < s) (hsK : s ≤ Knorm) :
    Tendsto
      (fun v : ℕ ↦ scalarFilter (1 / Knorm ^ 2) v (s ^ 2))
      atTop
      (𝓝 (1 : ℝ)) := by
  -- Rewrite to the geometric-power form and send that power to `0`.
  have hbase := one_sub_sq_div_sq_nonneg_lt_one hs hsK
  have hpow :
      Tendsto (fun v : ℕ ↦ (1 - s ^ 2 / Knorm ^ 2) ^ v) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hbase.1 hbase.2
  have hone : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  have hstep : 1 / Knorm ^ 2 * s ^ 2 = s ^ 2 / Knorm ^ 2 := by
    rw [one_div, div_eq_mul_inv, mul_comm]
  simpa only [scalarFilter_eq, hstep, sub_zero] using hone.sub hpow

/-- At step size `1 / Knorm ^ 2`, the Landweber inverse coefficient at `0 < s ≤ Knorm`
is at most `Real.sqrt v / Knorm` for every iteration index `v`. -/
theorem scalarFilter_sq_div_le
    {Knorm s : ℝ} {v : ℕ}
    (hs : 0 < s) (hsK : s ≤ Knorm) :
    scalarFilter (1 / Knorm ^ 2) v (s ^ 2) / s ≤
      Real.sqrt (v : ℝ) / Knorm := by
  -- Split off the trivial `v = 0` case before comparing the small- and large-`s` regimes.
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp [scalarFilter_eq]
  · have hKnorm : 0 < Knorm := lt_of_lt_of_le hs hsK
    have hbase := one_sub_sq_div_sq_nonneg_lt_one hs hsK
    have hx_le_one : s ^ 2 / Knorm ^ 2 ≤ 1 := sub_nonneg.mp hbase.1
    have hstep : 1 / Knorm ^ 2 * s ^ 2 = s ^ 2 / Knorm ^ 2 := by
      rw [one_div, div_eq_mul_inv, mul_comm]
    have hw_linear :
        scalarFilter (1 / Knorm ^ 2) v (s ^ 2) ≤ (v : ℝ) * (s ^ 2 / Knorm ^ 2) := by
      -- Bound the Landweber numerator by the Bernoulli linear term.
      have hneg : (-2 : ℝ) ≤ -(s ^ 2 / Knorm ^ 2) := by linarith
      have hpow := one_add_mul_le_pow hneg v
      rw [mul_neg, ← sub_eq_add_neg, ← sub_eq_add_neg] at hpow
      rw [scalarFilter_eq, hstep]
      linarith
    have hw_one : scalarFilter (1 / Knorm ^ 2) v (s ^ 2) ≤ 1 := by
      -- The filter never exceeds `1` because the remaining power is nonnegative.
      rw [scalarFilter_eq, hstep]
      exact sub_le_self _ (pow_nonneg hbase.1 v)
    have hsqrtv_pos : 0 < Real.sqrt (v : ℝ) := by
      positivity
    by_cases hsmall : s ≤ Knorm / Real.sqrt (v : ℝ)
    · -- For small `s`, the linear Landweber estimate is sharp enough.
      have hdiv_linear :
          scalarFilter (1 / Knorm ^ 2) v (s ^ 2) / s ≤
            (v : ℝ) * (s ^ 2 / Knorm ^ 2) / s := by
        have := div_le_div_of_nonneg_right hw_linear hs.le
        simpa using this
      refine hdiv_linear.trans ?_
      calc
        (v : ℝ) * (s ^ 2 / Knorm ^ 2) / s = (v : ℝ) * s / Knorm ^ 2 := by
          field_simp [hs.ne', hKnorm.ne']
        _ ≤ (v : ℝ) * (Knorm / Real.sqrt (v : ℝ)) / Knorm ^ 2 := by
          gcongr
        _ = Real.sqrt (v : ℝ) / Knorm := by
            have hsq := Real.sq_sqrt (Nat.cast_nonneg v)
            calc
              (v : ℝ) * (Knorm / Real.sqrt (v : ℝ)) / Knorm ^ 2 =
                  Real.sqrt (v : ℝ) ^ 2 * (Knorm / Real.sqrt (v : ℝ)) / Knorm ^ 2 := by
                    rw [hsq]
              _ = Real.sqrt (v : ℝ) / Knorm := by
                field_simp [hKnorm.ne', hsqrtv_pos.ne']
    · -- For large `s`, the trivial bound `w_v ≤ 1` is enough.
      have hlarge : Knorm / Real.sqrt (v : ℝ) ≤ s := le_of_not_ge hsmall
      have hdiv_one :
          scalarFilter (1 / Knorm ^ 2) v (s ^ 2) / s ≤ 1 / s := by
        have := div_le_div_of_nonneg_right hw_one hs.le
        simpa using this
      refine hdiv_one.trans ?_
      have hKdiv_pos : 0 < Knorm / Real.sqrt (v : ℝ) := by
        positivity
      have hrecip :
          1 / s ≤ 1 / (Knorm / Real.sqrt (v : ℝ)) :=
        one_div_le_one_div_of_le hKdiv_pos hlarge
      calc
        1 / s ≤ 1 / (Knorm / Real.sqrt (v : ℝ)) := hrecip
        _ = Real.sqrt (v : ℝ) / Knorm := by
            field_simp [hKnorm.ne', hsqrtv_pos.ne']

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The Landweber iteration matrix `G = I - τ Kᵀ K`. -/
@[expose] def iterationMatrix (K : Matrix n n ℝ) (τ : ℝ) : Matrix n n ℝ :=
  1 - τ • (Kᵀ * K)

/-- The zero-start finite-dimensional Landweber iterate for data `d`. -/
@[expose] def iterate (K : Matrix n n ℝ) (τ : ℝ) (d : EuclideanSpace ℝ n) :
    ℕ → EuclideanSpace ℝ n
  | 0 => 0
  | v + 1 =>
      Matrix.toEuclideanLin (iterationMatrix K τ) (iterate K τ d v) +
        Matrix.toEuclideanLin (τ • Kᵀ) d

/-- The Landweber iteration matrix is the identity minus the step size times `Kᵀ * K`. -/
theorem iterationMatrix_def (K : Matrix n n ℝ) (τ : ℝ) :
    iterationMatrix K τ = 1 - τ • (Kᵀ * K) := by
  -- This theorem restates the definition of `iterationMatrix`.
  rfl

/-- The finite-dimensional Landweber iteration starts at the zero vector. -/
theorem iterate_zero (K : Matrix n n ℝ) (τ : ℝ) (d : EuclideanSpace ℝ n) :
    iterate K τ d 0 = 0 := by
  -- The recursive definition assigns the zero vector at step `0`.
  rfl

/-- A Landweber step applies the iteration matrix to the current iterate and adds
the scaled transpose applied to the fixed data `d`. -/
theorem iterate_succ (K : Matrix n n ℝ) (τ : ℝ) (d : EuclideanSpace ℝ n) (v : ℕ) :
    iterate K τ d (v + 1) =
      Matrix.toEuclideanLin (iterationMatrix K τ) (iterate K τ d v) +
        Matrix.toEuclideanLin (τ • Kᵀ) d := by
  -- The successor case is the defining recursion for `iterate`.
  rfl

/-- Composing the Euclidean linear maps induced by two matrices applies their matrix product. -/
private lemma toEuclideanLin_mul_apply
    (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  exact (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A B) x).symm

/-- The sum of two matrix-induced applications is the application of the summed matrix. -/
private lemma toEuclideanLin_add_apply
    (A B : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    A.toEuclideanLin x + B.toEuclideanLin x = (A + B).toEuclideanLin x := by
  exact (LinearMap.congr_fun (map_add Matrix.toEuclideanLin A B) x).symm

/-- Under the factorization `K = U * diagonal s * Vᵀ`, the scaled transpose
`τ • Kᵀ` interchanges the two factors and scales the diagonal entries by `τ`. -/
private lemma scaledTranspose_eq_svdDiagonal
    (K U V : Matrix n n ℝ) (s : n → ℝ) (τ : ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    τ • Kᵀ = V * Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ := by
  have hdiag : τ • Matrix.diagonal s = Matrix.diagonal (fun i ↦ τ * s i) := by
    -- Scalar multiplication of a diagonal matrix acts entrywise on the diagonal function.
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  -- Rewrite the transpose in SVD coordinates and push the scalar into the diagonal matrix.
  calc
    τ • Kᵀ = τ • (V * Matrix.diagonal s * Uᵀ) := by
      rw [hK]
      simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    _ = (τ • (V * Matrix.diagonal s)) * Uᵀ := by
      rw [← Matrix.smul_mul]
    _ = (V * (τ • Matrix.diagonal s)) * Uᵀ := by
      rw [← Matrix.mul_smul]
    _ = V * Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ := by
      rw [hdiag]

/-- For an orthogonal factorization `K = U * diagonal s * Vᵀ`, the Landweber iteration
matrix `I - τ Kᵀ K` is diagonal in the right singular-vector basis, with entries
`1 - τ * s i ^ 2`. -/
lemma iterationMatrix_eq_svdDiagonal
    (K U V : Matrix n n ℝ) (s : n → ℝ) (τ : ℝ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    iterationMatrix K τ = V * Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Vᵀ := by
  have hU' : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hU
  have hV' : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hV
  have hKK :
      Kᵀ * K = V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ := by
    -- Compute `Kᵀ K` by cancelling the orthogonal middle factor `Uᵀ * U`.
    calc
      Kᵀ * K = (V * Matrix.diagonal s * Uᵀ) * (U * Matrix.diagonal s * Vᵀ) := by
        rw [hK]
        simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = V * (Matrix.diagonal s * (Uᵀ * U) * Matrix.diagonal s) * Vᵀ := by
        simp [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal s * Matrix.diagonal s) * Vᵀ := by
        rw [hU']
        simp [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ := by
        simp [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, pow_two]
  -- Rewrite `I` as `V * I * Vᵀ` so the whole expression stays in one spectral basis.
  calc
    iterationMatrix K τ = V * Vᵀ - τ • (V * Matrix.diagonal (fun i ↦ s i ^ 2) * Vᵀ) := by
      rw [iterationMatrix_def, hKK, ← hV']
    _ = V * ((1 : Matrix n n ℝ) - τ • Matrix.diagonal (fun i ↦ s i ^ 2)) * Vᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.smul_mul]
    _ = V * Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Vᵀ := by
      have hdiag :
          (1 : Matrix n n ℝ) - τ • Matrix.diagonal (fun i ↦ s i ^ 2) =
            Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) := by
        -- The diagonal entries become `1 - τ * s i ^ 2`, and all off-diagonal entries vanish.
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      rw [hdiag]

/-- With `V` orthogonal, one Landweber matrix step sends each diagonal coefficient
`c i` to `(1 - τ * s i ^ 2) * c i + τ * s i`. -/
private lemma svdFilterMatrix_succ
    (U V : Matrix n n ℝ) (s c : n → ℝ) (τ : ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ) :
    (V * Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Vᵀ) *
        (V * Matrix.diagonal c * Uᵀ) +
      V * Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ =
        V * Matrix.diagonal (fun i ↦ (1 - τ * s i ^ 2) * c i + τ * s i) * Uᵀ := by
  have hV' : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hV
  -- Cancel the orthogonal middle factor and then combine the two diagonal contributions.
  calc
    (V * Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Vᵀ) *
        (V * Matrix.diagonal c * Uᵀ) +
      V * Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ =
        V * (Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * (Vᵀ * V) * Matrix.diagonal c) * Uᵀ +
          V * Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ := by
      simp [Matrix.mul_assoc]
    _ = V * (Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Matrix.diagonal c) * Uᵀ +
          V * Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ := by
      rw [hV']
      simp [Matrix.mul_assoc]
    _ = V * ((Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Matrix.diagonal c) * Uᵀ) +
          V * (Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ) := by
      simp [Matrix.mul_assoc]
    _ = V * (((Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Matrix.diagonal c) * Uᵀ) +
          (Matrix.diagonal (fun i ↦ τ * s i) * Uᵀ)) := by
      rw [← Matrix.mul_add]
    _ = V * ((Matrix.diagonal (fun i ↦ 1 - τ * s i ^ 2) * Matrix.diagonal c +
          Matrix.diagonal (fun i ↦ τ * s i)) * Uᵀ) := by
      rw [← Matrix.add_mul]
    _ = V * Matrix.diagonal (fun i ↦ (1 - τ * s i ^ 2) * c i + τ * s i) * Uᵀ := by
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_add, Matrix.mul_assoc]

/-- The scalar filter coefficient `scalarFilter τ v (a ^ 2) / a` advances by multiplying
by `1 - τ * a ^ 2` and adding `τ * a`, including when `a = 0`. -/
lemma scalarFilter_sq_div_succ
    (τ a : ℝ) (v : ℕ) :
    (1 - τ * a ^ 2) * (Landweber.scalarFilter τ v (a ^ 2) / a) + τ * a =
      Landweber.scalarFilter τ (v + 1) (a ^ 2) / a := by
  by_cases ha : a = 0
  · -- The zero singular-value branch collapses to `0 = 0`.
    simp [ha]
  · -- Away from zero, multiply through by `a` and use the closed form of `Landweber.scalarFilter`.
    rw [Landweber.scalarFilter_eq, Landweber.scalarFilter_eq]
    field_simp [ha]
    rw [pow_succ]
    ring

/-- The zero-start Landweber iterate is the finite sum of the first `v` powers of
the iteration matrix applied to the fixed forcing vector `(τ • Kᵀ).toEuclideanLin d`. -/
theorem iterate_eq_sum_powers
    (K : Matrix n n ℝ) (τ : ℝ) (d : EuclideanSpace ℝ n) (v : ℕ) :
    iterate K τ d v =
      Finset.sum (Finset.range v) fun j ↦
        ((iterationMatrix K τ) ^ j).toEuclideanLin ((τ • Kᵀ).toEuclideanLin d) := by
  induction v with
  | zero =>
      -- The zero-start iterate and the empty geometric sum are both `0`.
      rw [iterate_zero]
      simp
  | succ v ih =>
      -- Apply the recursion once, then push `iterationMatrix K τ` through the finite sum.
      rw [iterate_succ, ih]
      have hmap :
          (iterationMatrix K τ).toEuclideanLin
              (Finset.sum (Finset.range v) fun j ↦
                ((iterationMatrix K τ) ^ j).toEuclideanLin ((τ • Kᵀ).toEuclideanLin d)) =
          Finset.sum (Finset.range v) fun j ↦
            (iterationMatrix K τ).toEuclideanLin
              (((iterationMatrix K τ) ^ j).toEuclideanLin ((τ • Kᵀ).toEuclideanLin d)) := by
        rw [map_sum]
      rw [hmap]
      calc
        Finset.sum (Finset.range v) (fun j ↦
            (iterationMatrix K τ).toEuclideanLin
              (((iterationMatrix K τ) ^ j).toEuclideanLin ((τ • Kᵀ).toEuclideanLin d))) +
            (τ • Kᵀ).toEuclideanLin d =
          Finset.sum (Finset.range v) (fun j ↦
              ((iterationMatrix K τ) ^ (j + 1)).toEuclideanLin
                ((τ • Kᵀ).toEuclideanLin d)) +
            ((iterationMatrix K τ) ^ 0).toEuclideanLin ((τ • Kᵀ).toEuclideanLin d) := by
          congr 1
          · refine Finset.sum_congr rfl ?_
            intro j hj
            rw [toEuclideanLin_mul_apply, pow_succ']
          · simp [Matrix.toEuclideanLin]
        _ = Finset.sum (Finset.range (v + 1)) (fun j ↦
            ((iterationMatrix K τ) ^ j).toEuclideanLin ((τ • Kᵀ).toEuclideanLin d)) := by
          simpa using
            (Finset.sum_range_succ'
              (fun j ↦ ((iterationMatrix K τ) ^ j).toEuclideanLin ((τ • Kᵀ).toEuclideanLin d))
              v).symm

/-- For an orthogonal factorization `K = U * diagonal s * Vᵀ`, the zero-start
Landweber iterate applies the singular-coordinate filter with coefficients
`scalarFilter τ v (s i ^ 2) / s i` to the data `d`. -/
theorem iterate_eq_svdFilter
    (K U V : Matrix n n ℝ) (s : n → ℝ) (τ : ℝ) (d : EuclideanSpace ℝ n) (v : ℕ)
    (hU : U ∈ Matrix.orthogonalGroup n ℝ)
    (hV : V ∈ Matrix.orthogonalGroup n ℝ)
    (hK : K = U * Matrix.diagonal s * Vᵀ) :
    iterate K τ d v =
      (V * Matrix.diagonal
        (fun i ↦ Landweber.scalarFilter τ v (s i ^ 2) / s i) * Uᵀ).toEuclideanLin d := by
  induction v with
  | zero =>
      -- The zero-step iterate and the zero filter both vanish.
      rw [iterate_zero]
      simp [Landweber.scalarFilter_eq]
  | succ v ih =>
      -- Match the iterate recursion with the diagonal filter recursion in SVD coordinates.
      rw [iterate_succ, ih, iterationMatrix_eq_svdDiagonal K U V s τ hU hV hK,
        scaledTranspose_eq_svdDiagonal K U V s τ hK, toEuclideanLin_mul_apply,
        toEuclideanLin_add_apply]
      rw [svdFilterMatrix_succ U V s
        (fun i ↦ Landweber.scalarFilter τ v (s i ^ 2) / s i) τ hV]
      have hdiag :
          Matrix.diagonal
              (fun i ↦
                (1 - τ * s i ^ 2) * (Landweber.scalarFilter τ v (s i ^ 2) / s i) + τ * s i) =
            Matrix.diagonal
              (fun i ↦ Landweber.scalarFilter τ (v + 1) (s i ^ 2) / s i) := by
        -- The diagonal entries evolve by the scalar Landweber recursion.
        ext i j
        by_cases hij : i = j
        · subst hij
          simp [scalarFilter_sq_div_succ]
        · simp [hij]
      rw [hdiag]

end Landweber
