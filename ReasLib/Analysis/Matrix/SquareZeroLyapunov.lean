/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, ReasLib, ReasBook
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# The Gram norm for square-zero matrices

A square-zero matrix strictly contracts in the Euclidean norm augmented
by the squared norm of its image.
-/

public section
noncomputable section

open scoped Matrix

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Euclidean Lyapunov norm induced by the sum of the identity and the Gram matrix of `J`. -/
def squareZeroLyapunovNorm (J : Matrix n n ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) J x‖ ^ 2)

/-- The square of the Lyapunov norm is the quadratic form of `I + Jᵀ J`. -/
theorem squareZeroLyapunovNorm_sq (J : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    squareZeroLyapunovNorm J x ^ 2 =
      inner ℝ x ((1 + Jᵀ * J).toEuclideanLin x) := by
  rw [squareZeroLyapunovNorm, Real.sq_sqrt (by positivity)]
  have hgram : (Jᵀ * J).toEuclideanLin = J.toEuclideanLin.adjoint ∘ₗ J.toEuclideanLin := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      conjTranspose_mul_self_toEuclideanLin J
  change _ = inner ℝ x (toLpLin 2 2 (1 + Jᵀ * J) x)
  rw [map_add]
  change _ = inner ℝ x ((toLpLin 2 2 (1 : Matrix n n ℝ) +
      (Jᵀ * J).toEuclideanLin) x)
  rw [LinearMap.add_apply, toLpLin_one, LinearMap.id_apply, hgram, LinearMap.comp_apply,
    inner_add_right, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  rfl

/-- A square-zero matrix contracts every vector in its Lyapunov norm by a common
factor strictly between zero and one. -/
theorem exists_squareZeroLyapunovNorm_contraction (J : Matrix n n ℝ) (hJ : J * J = 0) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, ∀ x : EuclideanSpace ℝ n,
      squareZeroLyapunovNorm J ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) J x) ≤ k * squareZeroLyapunovNorm J x := by
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) J
  let L : ℝ := ‖T‖
  let q : ℝ := (1 + L ^ 2) / (2 + L ^ 2)
  have hden : 0 < 2 + L ^ 2 := by positivity
  have hq : 0 < q := div_pos (by positivity) hden
  have hq' : q < 1 := (div_lt_one hden).2 (by linarith)
  refine ⟨Real.sqrt q, ⟨Real.sqrt_pos.2 hq, by simpa using Real.sqrt_lt_sqrt hq.le hq'⟩, ?_⟩
  intro x
  have hnil : T (T x) = 0 := by
    change J.toEuclideanLin (J.toEuclideanLin x) = 0
    rw [toEuclideanLin_mul_apply, hJ]
    change toLpLin 2 2 (0 : Matrix n n ℝ) x = 0
    simp
  have hbound : ‖T x‖ ^ 2 ≤ L ^ 2 * ‖x‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg (T x)) (mul_nonneg (norm_nonneg T) (norm_nonneg x))).2
      (T.le_opNorm x)
    simpa only [mul_pow] using h
  have hsq : ‖T x‖ ^ 2 ≤ q * (‖x‖ ^ 2 + ‖T x‖ ^ 2) := by
    dsimp only [q]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).2
    nlinarith [sq_nonneg ‖x‖]
  change Real.sqrt (‖T x‖ ^ 2 + ‖T (T x)‖ ^ 2) ≤
    Real.sqrt q * Real.sqrt (‖x‖ ^ 2 + ‖T x‖ ^ 2)
  rw [hnil, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
    ← Real.sqrt_mul hq.le]
  exact Real.sqrt_le_sqrt hsq

end Matrix
