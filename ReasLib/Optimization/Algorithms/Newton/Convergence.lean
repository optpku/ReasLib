/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import ReasLib.Analysis.Calculus.FDeriv.Inverse
public import ReasLib.Optimization.InexactNewton
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local linear convergence of inexact Newton iteration

Near a regular zero of a continuously differentiable map on a real Banach
space, an inexact Newton sequence converges if it starts sufficiently close
and its forcing terms are uniformly bounded below one.

For any target contraction factor strictly between the forcing bound and
one, each successive error contracts by at most that factor in the norm
induced by the derivative at the zero. Invertibility of the derivative
then gives convergence in the ambient norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 3.
-/

public section

open Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An iterate sequence `x` converges to `xStar`, and after applying `fderiv ℝ F xStar`
the norm of each successive error is at most `t` times that of the preceding error. -/
structure InexactNewtonLinearConvergence
    (F : E → E) (xStar : E) (t : ℝ) (x : ℕ → E) : Prop where
  tendsto : Tendsto x atTop (nhds xStar)
  linearRate :
    ∀ k : ℕ,
      ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖ ≤
        t * ‖fderiv ℝ F xStar (x k - xStar)‖

/-- Bundle convergence to `xStar` and the rate bound with factor `t` on all successive
errors measured after applying `fderiv ℝ F xStar`. -/
def InexactNewtonLinearConvergence.ofConditions
    {F : E → E} {xStar : E} {t : ℝ} {x : ℕ → E}
    (htendsto : Tendsto x atTop (nhds xStar))
    (hlinearRate : ∀ k : ℕ, ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖ ≤
      t * ‖fderiv ℝ F xStar (x k - xStar)‖) :
    InexactNewtonLinearConvergence F xStar t x where
  tendsto := htendsto
  linearRate := hlinearRate

/-- The convergence predicate holds exactly when the iterates tend to `xStar` and
satisfy the derivative-norm rate bound with factor `t` at every step. -/
theorem InexactNewtonLinearConvergence.spec
    {F : E → E} {xStar : E} {t : ℝ} {x : ℕ → E} :
    InexactNewtonLinearConvergence F xStar t x ↔
      Tendsto x atTop (nhds xStar) ∧
        ∀ k : ℕ,
          ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖ ≤
            t * ‖fderiv ℝ F xStar (x k - xStar)‖ := by
  constructor
  · intro h
    exact ⟨h.tendsto, h.linearRate⟩
  · rintro ⟨htendsto, hlinearRate⟩
    exact InexactNewtonLinearConvergence.ofConditions htendsto hlinearRate

/-- At a regular zero the derivative-induced norm and ambient norm bound each other using
the maximum of the derivative and inverse derivative operator norms. -/
private lemma source_norm_equiv_of_regular_zero
    (F : E → E) (xStar : E)
    (h_regular : IsRegularZero F xStar) :
    ∀ y : E,
      (1 / max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖) * ‖y‖ ≤
        ‖fderiv ℝ F xStar y‖ ∧
      ‖fderiv ℝ F xStar y‖ ≤
        max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * ‖y‖ := by
  let A := fderiv ℝ F xStar
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hAinv : A.IsInvertible := h_regular.2.2
  intro y
  by_cases hμ : μ = 0
  · -- In the degenerate `μ = 0` case, both `A` and `A.inverse` have zero norm, so both bounds
    -- collapse to the trivial zero inequality.
    have hA_norm : ‖A‖ = 0 := by
      have hA_le : ‖A‖ ≤ μ := le_max_left ‖A‖ ‖A.inverse‖
      rw [hμ] at hA_le
      exact le_antisymm hA_le (norm_nonneg _)
    have hAinv_norm : ‖A.inverse‖ = 0 := by
      have hAinv_le : ‖A.inverse‖ ≤ μ := le_max_right ‖A‖ ‖A.inverse‖
      rw [hμ] at hAinv_le
      exact le_antisymm hAinv_le (norm_nonneg _)
    have hA_zero : A = 0 := norm_eq_zero.mp hA_norm
    constructor
    · change (1 / μ) * ‖y‖ ≤ ‖A y‖
      simp [hμ, hA_zero]
    · change ‖A y‖ ≤ μ * ‖y‖
      simp [hμ, hA_zero]
  · -- For `μ > 0`, the upper bound comes from the operator norm of `A`, and the lower bound
    -- comes from applying the operator-norm bound to `A.inverse` and rewriting by invertibility.
    have hμ_nonneg : 0 ≤ μ := by
      exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ)
    have h_upper :
        ‖A y‖ ≤ μ * ‖y‖ := by
      calc
        ‖A y‖ ≤ ‖A‖ * ‖y‖ := A.le_opNorm y
        _ ≤ μ * ‖y‖ := by
          gcongr
          exact le_max_left ‖A‖ ‖A.inverse‖
    have h_inverse_bound :
        ‖y‖ ≤ μ * ‖A y‖ := by
      calc
        ‖y‖ = ‖A.inverse (A y)‖ := by rw [hAinv.inverse_apply_self]
        _ ≤ ‖A.inverse‖ * ‖A y‖ := A.inverse.le_opNorm (A y)
        _ ≤ μ * ‖A y‖ := by
          gcongr
          exact le_max_right ‖A‖ ‖A.inverse‖
    have h_lower :
        (1 / μ) * ‖y‖ ≤ ‖A y‖ := by
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ hμ_pos).2 (by simpa [mul_comm] using h_inverse_bound)
    simpa [A, μ] using And.intro h_lower h_upper

/-- At a regular zero the ambient norm is bounded by the derivative-induced norm multiplied
by the maximum of the derivative and inverse derivative operator norms. -/
private lemma ambient_norm_le_source_norm_of_regular_zero
    (F : E → E) (xStar : E)
    (h_regular : IsRegularZero F xStar) :
    ∀ y : E,
      ‖y‖ ≤
        max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ *
          ‖fderiv ℝ F xStar y‖ := by
  let A := fderiv ℝ F xStar
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hAinv : A.IsInvertible := h_regular.2.2
  intro y
  by_cases hμ : μ = 0
  · -- If `μ = 0`, then `A = 0`; invertibility forces the space to be trivial, so the estimate
    -- reduces to `0 ≤ 0`.
    have hA_norm : ‖A‖ = 0 := by
      have hA_le : ‖A‖ ≤ μ := le_max_left ‖A‖ ‖A.inverse‖
      rw [hμ] at hA_le
      exact le_antisymm hA_le (norm_nonneg _)
    have hA_zero : A = 0 := norm_eq_zero.mp hA_norm
    have hy_zero : y = 0 := by
      calc
        y = A.inverse (A y) := by rw [hAinv.inverse_apply_self]
        _ = 0 := by simp [hA_zero]
    simp [A, μ, hμ, hy_zero]
  · -- Otherwise, multiply the lower source-norm estimate by the positive scalar `μ`.
    have hμ_nonneg : 0 ≤ μ := by
      exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ)
    have hlower := (source_norm_equiv_of_regular_zero F xStar h_regular y).1
    have hmul :
        μ * ((1 / μ) * ‖y‖) ≤ μ * ‖A y‖ :=
      mul_le_mul_of_nonneg_left hlower hμ_nonneg
    calc
      ‖y‖ = μ * ((1 / μ) * ‖y‖) := by
        field_simp [hμ]
      _ ≤ μ * ‖A y‖ := hmul

/-- The first-order remainder bound at a zero bounds the residual norm by the sum of the
linearized norm and the remainder tolerance times the distance to the zero. -/
private lemma source_residual_bound
    (F : E → E) (xStar y : E) {γ : ℝ}
    (h_root : F xStar = 0)
    (h_remainder :
      ‖F y - F xStar - fderiv ℝ F xStar (y - xStar)‖ ≤
        γ * ‖y - xStar‖) :
    ‖F y‖ ≤ ‖fderiv ℝ F xStar (y - xStar)‖ + γ * ‖y - xStar‖ := by
  -- Rewrite `F y` as the linear part plus the first-order remainder and apply the triangle
  -- inequality.
  calc
    ‖F y‖ =
        ‖(F y - F xStar - fderiv ℝ F xStar (y - xStar)) +
            fderiv ℝ F xStar (y - xStar)‖ := by
          simp [h_root, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ ≤ ‖F y - F xStar - fderiv ℝ F xStar (y - xStar)‖ +
          ‖fderiv ℝ F xStar (y - xStar)‖ := norm_add_le _ _
    _ ≤ γ * ‖y - xStar‖ + ‖fderiv ℝ F xStar (y - xStar)‖ := by
      gcongr
    _ = ‖fderiv ℝ F xStar (y - xStar)‖ + γ * ‖y - xStar‖ := by ring

/-- Applying the current derivative to the next Newton error gives the sum of the residual and
the derivative perturbation applied to the current error, minus the first-order remainder. -/
private lemma inexact_newton_step_bracket_identity
    (F : E → E) (xStar : E)
    (x s r : ℕ → E) (ηSeq : ℕ → ℝ) (k : ℕ)
    (h_root : F xStar = 0)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq) :
    fderiv ℝ F (x k) (x (k + 1) - xStar) =
      r k + (fderiv ℝ F (x k) - fderiv ℝ F xStar) (x k - xStar) -
        (F (x k) - F xStar - fderiv ℝ F xStar (x k - xStar)) := by
  let A := fderiv ℝ F xStar
  let B := fderiv ℝ F (x k)
  let e : E := x k - xStar
  have hupdate := h_inexact.update k
  have hlin := h_inexact.linearSystem k
  -- Rewrite the error before estimating the norm of the resulting expression.
  calc
    B (x (k + 1) - xStar) = B (e + s k) := by
      congr 1
      dsimp [e]
      rw [hupdate]
      abel
    _ = B e + B (s k) := by
      rw [B.map_add]
    _ = B e + (-F (x k) + r k) := by
      rw [hlin]
    _ = r k + B e - F (x k) := by
      abel
    _ = r k + (B - A) e - (F (x k) - F xStar - A e) := by
      dsimp [A, B, e]
      simp [h_root]
      abel

/-- If the inverse of B is γ-close to the inverse of A, then applying A after the inverse
of B increases the norm by at most a factor of 1 + μ γ for the specified μ. -/
private lemma source_inverse_prefactor_bound
    (A B : E →L[ℝ] E) (μ γ : ℝ)
    (hAinv : A.IsInvertible)
    (hμ : μ = max ‖A‖ ‖A.inverse‖)
    (hγ_nonneg : 0 ≤ γ)
    (hBclose : ‖B.inverse - A.inverse‖ ≤ γ) :
    ∀ z : E, ‖A (B.inverse z)‖ ≤ (1 + μ * γ) * ‖z‖ := by
  intro z
  have hAterm :
      ‖A ((B.inverse - A.inverse) z)‖ ≤
        (‖A‖ * ‖B.inverse - A.inverse‖) * ‖z‖ := by
    -- Bound the perturbation term by the operator norms of `A` and `B.inverse - A.inverse`.
    calc
      ‖A ((B.inverse - A.inverse) z)‖ ≤ ‖A‖ * ‖(B.inverse - A.inverse) z‖ := A.le_opNorm _
      _ ≤ ‖A‖ * (‖B.inverse - A.inverse‖ * ‖z‖) := by
        gcongr
        exact (B.inverse - A.inverse).le_opNorm z
      _ = (‖A‖ * ‖B.inverse - A.inverse‖) * ‖z‖ := by
        ring
  -- Split `A (B⁻¹ z)` into the exact identity part `z` and the inverse perturbation term.
  calc
    ‖A (B.inverse z)‖ = ‖z + A ((B.inverse - A.inverse) z)‖ := by
      congr 1
      calc
        A (B.inverse z) = A (A.inverse z + (B.inverse - A.inverse) z) := by
          congr 1
          simp [sub_eq_add_neg]
        _ = A (A.inverse z) + A ((B.inverse - A.inverse) z) := by
          rw [A.map_add]
        _ = z + A ((B.inverse - A.inverse) z) := by
          rw [hAinv.self_apply_inverse]
    _ ≤ ‖z‖ + ‖A ((B.inverse - A.inverse) z)‖ := norm_add_le _ _
    _ ≤ ‖z‖ + (‖A‖ * ‖B.inverse - A.inverse‖) * ‖z‖ := by
      simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hAterm ‖z‖
    _ ≤ ‖z‖ + (‖A‖ * γ) * ‖z‖ := by
      gcongr
    _ ≤ ‖z‖ + (μ * γ) * ‖z‖ := by
      gcongr
      rw [hμ]
      exact le_max_left ‖A‖ ‖A.inverse‖
    _ = (1 + μ * γ) * ‖z‖ := by
      ring

/-- The local derivative and remainder bounds give a one-step bound in the derivative-induced
norm for an inexact Newton sequence. -/
private lemma inexact_newton_source_norm_step_estimate
    (F : E → E) (xStar : E) (η γ : ℝ)
    (x s r : ℕ → E) (ηSeq : ℕ → ℝ) (k : ℕ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hγ_nonneg : 0 ≤ γ)
    (h_inexact : IsInexactNewtonSequence F x s r ηSeq)
    (hηk : ηSeq k ≤ η)
    (h_local :
      (fderiv ℝ F (x k)).IsInvertible ∧
      ‖fderiv ℝ F (x k) - fderiv ℝ F xStar‖ ≤ γ ∧
      ‖(fderiv ℝ F (x k)).inverse - (fderiv ℝ F xStar).inverse‖ ≤ γ ∧
      ‖F (x k) - F xStar - fderiv ℝ F xStar (x k - xStar)‖ ≤ γ * ‖x k - xStar‖)
    (hambient :
      ‖x k - xStar‖ ≤
        max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ *
          ‖fderiv ℝ F xStar (x k - xStar)‖) :
    ‖fderiv ℝ F xStar (x (k + 1) - xStar)‖ ≤
      (1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) *
        (η * (1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) +
          2 * max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) *
        ‖fderiv ℝ F xStar (x k - xStar)‖ := by
  let A := fderiv ℝ F xStar
  let B := fderiv ℝ F (x k)
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  let e : E := x k - xStar
  let z : E := r k + (B - A) e - (F (x k) - F xStar - A e)
  have hμ_nonneg : 0 ≤ μ := by
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have hAinv : A.IsInvertible := h_regular.2.2
  have hBinv : B.IsInvertible := h_local.1
  have h_root : F xStar = 0 := h_regular.1
  have hstep :
      x (k + 1) - xStar = B.inverse z := by
    -- Apply the inverse of the current derivative to the error decomposition.
    have hbracket : B (x (k + 1) - xStar) = z := by
      simpa [A, B, e, z] using
        inexact_newton_step_bracket_identity F xStar x s r ηSeq k h_root h_inexact
    have hstep' : B.inverse (B (x (k + 1) - xStar)) = B.inverse z := congrArg B.inverse hbracket
    simpa [hBinv.inverse_apply_self] using hstep'
  have hresidual :
      ‖r k‖ ≤ η * ‖F (x k)‖ := by
    exact le_trans (h_inexact.residualBound k) <|
      mul_le_mul_of_nonneg_right hηk (norm_nonneg _)
  have hremainder :
      ‖F (x k) - F xStar - A e‖ ≤ γ * ‖e‖ := by
    simpa [A, e] using h_local.2.2.2
  have hderiv_term :
      ‖(B - A) e‖ ≤ γ * ‖e‖ := by
    calc
      ‖(B - A) e‖ ≤ ‖B - A‖ * ‖e‖ := (B - A).le_opNorm e
      _ ≤ γ * ‖e‖ := by
        gcongr
        exact h_local.2.1
  have hsource_residual :
      ‖F (x k)‖ ≤ ‖A e‖ + γ * ‖e‖ := by
    simpa [A, e] using source_residual_bound F xStar (x k) h_root hremainder
  have hz_triangle :
      ‖z‖ ≤ ‖r k‖ + ‖(B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
    have hz₁ :
        ‖z‖ ≤ ‖r k + (B - A) e‖ + ‖F (x k) - F xStar - A e‖ := by
      simpa [z] using norm_sub_le (r k + (B - A) e) (F (x k) - F xStar - A e)
    have hz₂ :
        ‖r k + (B - A) e‖ ≤ ‖r k‖ + ‖(B - A) e‖ := norm_add_le _ _
    linarith
  have hz_raw :
      ‖z‖ ≤ η * (‖A e‖ + γ * ‖e‖) + γ * ‖e‖ + γ * ‖e‖ := by
    have hz₃ : ‖z‖ ≤ η * ‖F (x k)‖ + γ * ‖e‖ + γ * ‖e‖ := by
      nlinarith [hz_triangle, hresidual, hderiv_term, hremainder]
    exact hz₃.trans <| add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_left hsource_residual hη_nonneg) _) _
  have hγambient :
      γ * ‖e‖ ≤ γ * (μ * ‖A e‖) :=
    mul_le_mul_of_nonneg_left hambient hγ_nonneg
  have hηpart :
      η * (‖A e‖ + γ * ‖e‖) ≤ η * (‖A e‖ + γ * (μ * ‖A e‖)) :=
    mul_le_mul_of_nonneg_left
      (by simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hγambient ‖A e‖)
      hη_nonneg
  have hz_bound :
      ‖z‖ ≤ (η * (1 + μ * γ) + 2 * μ * γ) * ‖A e‖ := by
    have htail :
        γ * ‖e‖ + γ * ‖e‖ ≤ γ * (μ * ‖A e‖) + γ * (μ * ‖A e‖) := by
      nlinarith [hγambient]
    calc
      ‖z‖ ≤ η * (‖A e‖ + γ * ‖e‖) + γ * ‖e‖ + γ * ‖e‖ := hz_raw
      _ ≤ η * (‖A e‖ + γ * (μ * ‖A e‖)) + γ * (μ * ‖A e‖) + γ * (μ * ‖A e‖) := by
        nlinarith [hηpart, htail]
      _ = (η * (1 + μ * γ) + 2 * μ * γ) * ‖A e‖ := by
        ring
  have hprefactor :
      ‖A (B.inverse z)‖ ≤ (1 + μ * γ) * ‖z‖ :=
    source_inverse_prefactor_bound A B μ γ hAinv rfl hγ_nonneg h_local.2.2.1 z
  have hpref_nonneg : 0 ≤ 1 + μ * γ :=
    add_nonneg zero_le_one (mul_nonneg hμ_nonneg hγ_nonneg)
  -- Apply the bracket rewrite, then bound the prefactor and the bracket separately.
  calc
    ‖A (x (k + 1) - xStar)‖ = ‖A (B.inverse z)‖ := by
      rw [hstep]
    _ ≤ (1 + μ * γ) * ‖z‖ := hprefactor
    _ ≤ (1 + μ * γ) * ((η * (1 + μ * γ) + 2 * μ * γ) * ‖A e‖) := by
      exact mul_le_mul_of_nonneg_left hz_bound hpref_nonneg
    _ = (1 + μ * γ) * (η * (1 + μ * γ) + 2 * μ * γ) * ‖A e‖ := by
      ring
    _ = (1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) *
          (η * (1 + max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) +
            2 * max ‖fderiv ℝ F xStar‖ ‖(fderiv ℝ F xStar).inverse‖ * γ) *
          ‖fderiv ℝ F xStar (x k - xStar)‖ := by
      simp [A, μ, e]

/-- The one-step coefficient tends to η as γ tends to zero, so a positive γ makes the
coefficient at most t whenever 0 ≤ η < t. -/
private lemma exists_gamma_for_source_contraction
    (μ η t : ℝ)
    (hμ_nonneg : 0 ≤ μ)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_t : η < t) :
    ∃ γ > 0, (1 + μ * γ) * (η * (1 + μ * γ) + 2 * μ * γ) ≤ t := by
  by_cases hμ : μ = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    simpa [hμ] using hη_lt_t.le
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ)
    let α : ℝ := min 1 ((t - η) / (3 * η + 4))
    have hden_pos : 0 < 3 * η + 4 := by
      nlinarith
    have hratio_pos : 0 < (t - η) / (3 * η + 4) := by
      exact div_pos (sub_pos.mpr hη_lt_t) hden_pos
    have hα_pos : 0 < α := by
      dsimp [α]
      exact lt_min zero_lt_one hratio_pos
    have hα_nonneg : 0 ≤ α := le_of_lt hα_pos
    have hα_le_one : α ≤ 1 := by
      dsimp [α]
      exact min_le_left _ _
    have hα_le_ratio : α ≤ (t - η) / (3 * η + 4) := by
      dsimp [α]
      exact min_le_right _ _
    have hαsq_le : α ^ 2 ≤ α := by
      simpa [pow_two] using mul_le_of_le_one_right hα_nonneg hα_le_one
    have hcoeff :
        (1 + α) * (η * (1 + α) + 2 * α) ≤ η + α * (3 * η + 4) := by
      calc
        (1 + α) * (η * (1 + α) + 2 * α)
            = η + 2 * η * α + η * α ^ 2 + 2 * α + 2 * α ^ 2 := by ring
        _ ≤ η + 2 * η * α + η * α + 2 * α + 2 * α := by
          gcongr
        _ = η + α * (3 * η + 4) := by
          ring
    have hmul : α * (3 * η + 4) ≤ t - η := by
      exact (le_div_iff₀ hden_pos).mp hα_le_ratio
    have hfinal : η + α * (3 * η + 4) ≤ t := by
      nlinarith
    let γ : ℝ := α / μ
    have hγ_pos : 0 < γ := by
      dsimp [γ]
      exact div_pos hα_pos hμ_pos
    have hμγ : μ * γ = α := by
      dsimp [γ]
      field_simp [hμ_pos.ne']
    have htwo : 2 * μ * γ = 2 * α := by
      calc
        2 * μ * γ = 2 * (μ * γ) := by ring
        _ = 2 * α := by rw [hμγ]
    refine ⟨γ, hγ_pos, ?_⟩
    calc
      (1 + μ * γ) * (η * (1 + μ * γ) + 2 * μ * γ)
          = (1 + α) * (η * (1 + α) + 2 * μ * γ) := by rw [hμγ]
      _ = (1 + α) * (η * (1 + α) + 2 * α) := by rw [htwo]
      _ ≤ η + α * (3 * η + 4) := hcoeff
      _ ≤ t := hfinal

/-- If the image errors under an invertible continuous linear map contract at each step
by a factor 0 ≤ t < 1, then the original sequence converges to xStar. -/
theorem ContinuousLinearMap.IsInvertible.tendsto_of_image_error_contracts
    {A : E →L[ℝ] E} (hAinv : A.IsInvertible)
    {xStar : E} {t : ℝ} {x : ℕ → E}
    (h0t : 0 ≤ t) (ht : t < 1)
    (hlinear :
      ∀ k : ℕ,
        ‖A (x (k + 1) - xStar)‖ ≤
          t * ‖A (x k - xStar)‖) :
    Tendsto x atTop (nhds xStar) := by
  have hpow :
      ∀ k : ℕ, ‖A (x k - xStar)‖ ≤ t ^ k * ‖A (x 0 - xStar)‖ := by
    intro k
    induction k with
    | zero =>
        simp
    | succ k hk =>
        -- Iterate the one-step contraction to obtain the geometric bound on the image errors.
        calc
          ‖A (x (k + 1) - xStar)‖ ≤ t * ‖A (x k - xStar)‖ := hlinear k
          _ ≤ t * (t ^ k * ‖A (x 0 - xStar)‖) := by
            exact mul_le_mul_of_nonneg_left hk h0t
          _ = t ^ (k + 1) * ‖A (x 0 - xStar)‖ := by
            rw [pow_succ']
            ring
  have hpow_tendsto :
      Tendsto (fun k : ℕ ↦ t ^ k * ‖A (x 0 - xStar)‖) atTop (nhds 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one h0t ht).mul_const ‖A (x 0 - xStar)‖
  have herror_tendsto :
      Tendsto (fun k : ℕ ↦ x k - xStar) atTop (nhds 0) := by
    refine squeeze_zero_norm (a := fun k : ℕ ↦ ‖A.inverse‖ * (t ^ k * ‖A (x 0 - xStar)‖)) ?_ ?_
    · intro k
      -- Convert the decay of the image errors to ambient decay through the inverse map.
      calc
        ‖x k - xStar‖ = ‖A.inverse (A (x k - xStar))‖ := by
          rw [hAinv.inverse_apply_self]
        _ ≤ ‖A.inverse‖ * ‖A (x k - xStar)‖ := A.inverse.le_opNorm _
        _ ≤ ‖A.inverse‖ * (t ^ k * ‖A (x 0 - xStar)‖) := by
          gcongr
          exact hpow k
    · simpa [zero_mul] using hpow_tendsto.const_mul ‖A.inverse‖
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using herror_tendsto.const_add xStar

/-- Let xStar be a regular zero of F on a real Banach space and let 0 ≤ η < t < 1.
There is a positive radius such that every inexact Newton sequence starting within
that radius with forcing terms at most η converges to xStar. At every step its error
in the norm induced by the derivative at xStar contracts by a factor at most t. -/
theorem inexactNewton_converges_linearly [CompleteSpace E]
    (F : E → E) (xStar : E) (η t : ℝ)
    (h_regular : IsRegularZero F xStar)
    (hη_nonneg : 0 ≤ η)
    (hη_lt_t : η < t)
    (ht_lt_one : t < 1) :
    ∃ ε > 0, ∀ x s r : ℕ → E, ∀ ηSeq : ℕ → ℝ,
      ‖x 0 - xStar‖ ≤ ε →
      IsInexactNewtonSequence F x s r ηSeq →
      (∀ k : ℕ, ηSeq k ≤ η) →
      InexactNewtonLinearConvergence F xStar t x := by
  let A := fderiv ℝ F xStar
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hAinv : A.IsInvertible := h_regular.2.2
  have hcontDiffAt : ContDiffAt ℝ 1 F xStar := h_regular.contDiffAt
  have hsource :
      ∀ y : E, (1 / μ) * ‖y‖ ≤ ‖A y‖ ∧ ‖A y‖ ≤ μ * ‖y‖ := by
    simpa [A, μ] using source_norm_equiv_of_regular_zero F xStar h_regular
  have hambient :
      ∀ y : E, ‖y‖ ≤ μ * ‖A y‖ := by
    simpa [A, μ] using ambient_norm_le_source_norm_of_regular_zero F xStar h_regular
  have hμ_nonneg : 0 ≤ μ := by
    exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
  have ht_pos : 0 < t := lt_of_le_of_lt hη_nonneg hη_lt_t
  have h0t : 0 ≤ t := le_of_lt ht_pos
  -- Choose a tolerance for which the local one-step estimate gives factor t.
  rcases exists_gamma_for_source_contraction μ η t hμ_nonneg hη_nonneg hη_lt_t with
    ⟨γ, hγ_pos, hγcontract⟩
  rcases hcontDiffAt.exists_fderiv_inverse_remainder_bounds hAinv hγ_pos with
    ⟨δ, hδ, hlocal⟩
  let ε : ℝ := min (δ / 2) (δ / (μ ^ 2 + 1))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min ?_ ?_
    · exact half_pos hδ
    · have hden_pos : 0 < μ ^ 2 + 1 := by
        nlinarith [sq_nonneg μ]
      exact div_pos hδ hden_pos
  refine ⟨ε, hε_pos, ?_⟩
  intro x s r ηSeq hx0 h_inexact hηSeq
  have hε_lt_δ : ε < δ := by
    have hhalf_lt : δ / 2 < δ := by
      nlinarith [hδ]
    exact lt_of_le_of_lt (min_le_left _ _) hhalf_lt
  have hε_le_source : ε ≤ δ / (μ ^ 2 + 1) := by
    dsimp [ε]
    exact min_le_right _ _
  have hx0_ball : ‖x 0 - xStar‖ < δ := lt_of_le_of_lt hx0 hε_lt_δ
  have hμsq_div_lt : μ ^ 2 * (δ / (μ ^ 2 + 1)) < δ := by
    have hden_pos : 0 < μ ^ 2 + 1 := by
      nlinarith [sq_nonneg μ]
    have hfrac_lt_one : μ ^ 2 / (μ ^ 2 + 1) < 1 := by
      exact (div_lt_iff₀ hden_pos).2 (by nlinarith)
    calc
      μ ^ 2 * (δ / (μ ^ 2 + 1)) = (μ ^ 2 / (μ ^ 2 + 1)) * δ := by
        ring
      _ < 1 * δ := by
        exact mul_lt_mul_of_pos_right hfrac_lt_one hδ
      _ = δ := by ring
  have hInvariant :
      ∀ k : ℕ,
        ‖A (x k - xStar)‖ ≤ t ^ k * ‖A (x 0 - xStar)‖ ∧
          ‖x k - xStar‖ < δ := by
    intro k
    induction k with
    | zero =>
        exact ⟨by simp [A], hx0_ball⟩
    | succ k hk =>
        rcases hk with ⟨hk_rate, hk_ball⟩
        have hlocalk := hlocal hk_ball
        have hkambient :
            ‖x k - xStar‖ ≤ μ * ‖A (x k - xStar)‖ := by
          simpa [A, μ] using hambient (x k - xStar)
        have hk_step :
            ‖A (x (k + 1) - xStar)‖ ≤
              (1 + μ * γ) * (η * (1 + μ * γ) + 2 * μ * γ) *
                ‖A (x k - xStar)‖ := by
          simpa [A, μ] using
            inexact_newton_source_norm_step_estimate F xStar η γ x s r ηSeq k h_regular
              hη_nonneg (le_of_lt hγ_pos) h_inexact (hηSeq k) hlocalk hkambient
        have hk_linear :
            ‖A (x (k + 1) - xStar)‖ ≤ t * ‖A (x k - xStar)‖ := by
          exact le_trans hk_step <|
            mul_le_mul_of_nonneg_right hγcontract (norm_nonneg _)
        have hk_rate_succ :
            ‖A (x (k + 1) - xStar)‖ ≤ t ^ (k + 1) * ‖A (x 0 - xStar)‖ := by
          calc
            ‖A (x (k + 1) - xStar)‖ ≤ t * ‖A (x k - xStar)‖ := hk_linear
            _ ≤ t * (t ^ k * ‖A (x 0 - xStar)‖) := by
              exact mul_le_mul_of_nonneg_left hk_rate h0t
            _ = t ^ (k + 1) * ‖A (x 0 - xStar)‖ := by
              rw [pow_succ']
              ring
        have hsource0 :
            ‖A (x 0 - xStar)‖ ≤ μ * ‖x 0 - xStar‖ := by
          simpa [A, μ] using (hsource (x 0 - xStar)).2
        have hk_ball_le :
            ‖x (k + 1) - xStar‖ ≤ μ ^ 2 * ‖x 0 - xStar‖ := by
          have hk_pow_le_one : t ^ (k + 1) ≤ 1 := pow_le_one₀ h0t ht_lt_one.le
          calc
            ‖x (k + 1) - xStar‖ ≤ μ * ‖A (x (k + 1) - xStar)‖ := by
              simpa [A, μ] using hambient (x (k + 1) - xStar)
            _ ≤ μ * (t ^ (k + 1) * ‖A (x 0 - xStar)‖) := by
              gcongr
            _ ≤ μ * ‖A (x 0 - xStar)‖ := by
              have htmp :
                  t ^ (k + 1) * ‖A (x 0 - xStar)‖ ≤ ‖A (x 0 - xStar)‖ := by
                exact mul_le_of_le_one_left (norm_nonneg _) hk_pow_le_one
              exact mul_le_mul_of_nonneg_left htmp hμ_nonneg
            _ ≤ μ * (μ * ‖x 0 - xStar‖) := by
              gcongr
            _ = μ ^ 2 * ‖x 0 - xStar‖ := by
              ring
        have hk_ball_eps :
            μ ^ 2 * ‖x 0 - xStar‖ ≤ μ ^ 2 * ε :=
          mul_le_mul_of_nonneg_left hx0 (sq_nonneg μ)
        have hk_ball_source :
            μ ^ 2 * ε ≤ μ ^ 2 * (δ / (μ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hε_le_source (sq_nonneg μ)
        have hk_ball_succ :
            ‖x (k + 1) - xStar‖ < δ := by
          exact lt_of_le_of_lt (le_trans hk_ball_le (le_trans hk_ball_eps hk_ball_source))
            hμsq_div_lt
        exact ⟨hk_rate_succ, hk_ball_succ⟩
  have hlinear :
      ∀ k : ℕ,
        ‖A (x (k + 1) - xStar)‖ ≤ t * ‖A (x k - xStar)‖ := by
    intro k
    have hk_ball := (hInvariant k).2
    have hkambient :
        ‖x k - xStar‖ ≤ μ * ‖A (x k - xStar)‖ := by
      simpa [A, μ] using hambient (x k - xStar)
    have hk_step :
        ‖A (x (k + 1) - xStar)‖ ≤
          (1 + μ * γ) * (η * (1 + μ * γ) + 2 * μ * γ) *
            ‖A (x k - xStar)‖ := by
      simpa [A, μ] using
        inexact_newton_source_norm_step_estimate F xStar η γ x s r ηSeq k h_regular
          hη_nonneg (le_of_lt hγ_pos) h_inexact (hηSeq k) (hlocal hk_ball) hkambient
    exact le_trans hk_step <|
      mul_le_mul_of_nonneg_right hγcontract (norm_nonneg _)
  refine InexactNewtonLinearConvergence.ofConditions
    (hAinv.tendsto_of_image_error_contracts h0t ht_lt_one hlinear) ?_
  intro k
  simpa [A] using hlinear k
