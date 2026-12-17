/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ConjugateGradient.Comparison

/-! # Stability of gradient updates relative to a fixed positive Hessian -/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {H : E →L[ℝ] E} {m L : ℝ} {g d y : E}

theorem quadratic_step_nonneg (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫) :
    0 ≤ step H g d :=
  div_nonneg (sq_nonneg _) ((mul_nonneg hm.le (sq_nonneg _)).trans (hp _))

theorem quadratic_step_scaled (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    (hd : ⟪g, d⟫ = -‖g‖ ^ 2) :
    step H g d * ‖d‖ ≤ ‖g‖ / m := by
  by_cases hz : d = 0
  · rw [hz, norm_zero, mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  calc
    _ = step H g d * (m * ‖d‖ ^ 2) := by ring
    _ ≤ step H g d * ⟪H d, d⟫ :=
      mul_le_mul_of_nonneg_left (hp d) (quadratic_step_nonneg hm hp)
    _ = ‖g‖ * ‖g‖ := by rw [step_mul_curvature hm hp hd, pow_two]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_of_descent hd) (norm_nonneg _)

theorem quadratic_step_le (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    (hd : ⟪g, d⟫ = -‖g‖ ^ 2) : |step H g d| ≤ 1 / m := by
  rw [abs_of_nonneg (quadratic_step_nonneg hm hp)]
  by_cases hz : d = 0
  · simp [step, hz, hm.le]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  refine (quadratic_step_scaled hm hp hd).trans ?_
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (norm_le_of_descent hd) hm.le

theorem quadratic_gradient_le (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    (hd : ⟪g, d⟫ = -‖g‖ ^ 2) :
    ‖g + step H g d • H d‖ ≤ (1 + ‖H‖ / m) * ‖g‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (quadratic_step_nonneg hm hp),
    add_mul, one_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (H.le_opNorm d)
    (quadratic_step_nonneg hm hp)).trans ?_)
  rw [mul_left_comm, div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (quadratic_step_scaled hm hp hd) (norm_nonneg _)

/-- The exact line-search condition turns a gradient error into a scalar residual. -/
theorem step_error {a ε : ℝ} (hd : ⟪g, d⟫ = -‖g‖ ^ 2) (hy : ⟪y, d⟫ = 0)
    (he : ‖y - (g + a • H d)‖ ≤ ε) :
    |⟪H d, d⟫ * a - ‖g‖ ^ 2| ≤ ε * ‖d‖ := by
  have h := (abs_real_inner_le_norm (y - (g + a • H d)) d).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, hy, hd, zero_sub, abs_neg,
    add_comm, mul_comm a, ← sub_eq_add_neg] at h
  exact h

theorem add_step_difference (H : E →L[ℝ] E) (g d G D : E) (a b : ℝ) :
    ‖(g + a • H d) - (G + b • H D)‖ ≤
      ‖g - G‖ + ‖H‖ * (|a - b| * ‖d‖ + |b| * ‖d - D‖) := by
  rw [add_sub_add_comm, ← map_smul, ← map_smul, ← map_sub]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((H.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (smul_diff_le _ _ _ _) (norm_nonneg _))))

/-- Uniform comparison of the next gradient to an exact quadratic step,
allowing an error ε in the linearisation of the actual gradient. -/
theorem exists_gradient_bound {C : ℝ} (hm : 0 < m) (hp : ∀ z, m * ‖z‖ ^ 2 ≤ ⟪H z, z⟫)
    (hL : 1 / m ≤ L) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g d y G D : E} {ε a : ℝ}, 0 ≤ ε →
      ⟪g, d⟫ = -‖g‖ ^ 2 → ⟪G, D⟫ = -‖G‖ ^ 2 → ⟪y, d⟫ = 0 →
      |a| ≤ L → ‖y - (g + a • H d)‖ ≤ ε → ‖g - G‖ ≤ C * ε → ‖d - D‖ ≤ C * ε →
      ‖y - (G + step H G D • H D)‖ ≤ K * ε := by
  have hl : 0 ≤ L := le_trans (by positivity) hL
  let T := 4 * (1 + C + L * (‖H‖ * C)) / m
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨1 + (C + ‖H‖ * (T + L * C)), by positivity, ?_⟩
  intro g d y G D ε a hε hd hD hy ha he eg ed
  have hnum : |⟪H d, d⟫ * a - ⟪H D, D⟫ * step H G D| ≤
      ((1 + C) * ε) * (‖d‖ + ‖D‖) := by
    rw [mul_comm ⟪H D, D⟫, step_mul_curvature hm hp hD, add_mul, one_mul, add_mul]
    refine (abs_sub_le _ (‖g‖ ^ 2) _).trans (add_le_add ?_ ?_)
    · exact (step_error hd hy he).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε)
    · exact (sq_diff_le g G).trans
        (mul_le_mul eg (add_le_add (norm_le_of_descent hd) (norm_le_of_descent hD))
          (by positivity) (by positivity))
  have hden : |⟪H d, d⟫ - ⟪H D, D⟫| ≤ ‖H‖ * (C * ε) * (‖d‖ + ‖D‖) := by
    refine (curvature_diff_le H d D).trans ?_
    gcongr
  have hb := (quadratic_step_le hm hp hD).trans hL
  have hsc : |a - step H G D| * ‖d‖ ≤ T * ε := by
    refine (scaled_diff_le (norm_nonneg d) (norm_nonneg D) hm (by positivity :
      0 ≤ (1 + C) * ε) (by positivity : 0 ≤ ‖H‖ * (C * ε))
        (hp d) (hp D) ha hb hnum hden).trans_eq ?_
    unfold T
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub y (g + a • H d) _).trans ?_
  refine (add_le_add he (add_step_difference H g d G D a _)).trans ?_
  calc
    _ ≤ ε + (C * ε + ‖H‖ * (T * ε + L * (C * ε))) := by gcongr
    _ = _ := by ring

end NonlinearCG

end
