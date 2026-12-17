/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ConjugateGradient.Comparison

/-! # Stability of the Fletcher–Reeves and Polak–Ribière–Polyak updates -/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonlinearCG

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {q L : ℝ} {g d y : E}

theorem shift_bound (hq : |q| ≤ 1) (hy : ‖y‖ ≤ L * ‖g‖) :
    ‖y - q • g‖ ≤ (L + 1) * ‖g‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, add_mul]
  exact add_le_add hy (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

theorem coeff_scaled (hq : |q| ≤ 1) (hy : ‖y‖ ≤ L * ‖g‖) :
    |coeff q g y| * ‖g‖ ≤ (L + 1) * ‖y‖ := by
  by_cases hg : g = 0
  · have hy0 : y = 0 := by simpa [hg] using hy
    simp [hg, hy0]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hg)
  rw [mul_assoc, ← pow_two, coeff, abs_div, abs_of_nonneg (sq_nonneg ‖g‖),
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [mul_comm (L + 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (shift_bound hq hy) (norm_nonneg _)

theorem coeff_le (hL : 0 ≤ L) (hq : |q| ≤ 1) (hy : ‖y‖ ≤ L * ‖g‖) :
    |coeff q g y| ≤ (L + 1) * L := by
  by_cases hg : g = 0
  · simp only [coeff, hg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, div_zero, abs_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hg)
  rw [mul_assoc]
  exact (coeff_scaled hq hy).trans (mul_le_mul_of_nonneg_left hy (by positivity))

theorem direction_le {B : ℝ} (hB : 0 ≤ B) (hq : |q| ≤ 1)
    (hy : ‖y‖ ≤ L * ‖g‖) (hd : ‖d‖ ≤ B * ‖g‖) :
    ‖direction q g d y‖ ≤ (1 + B * (L + 1)) * ‖y‖ := by
  refine (norm_add_le (-y) _).trans ?_
  rw [norm_smul, norm_neg, Real.norm_eq_abs, add_mul, one_mul]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_)
  rw [mul_left_comm, mul_assoc B]
  exact mul_le_mul_of_nonneg_left (coeff_scaled hq hy) hB

theorem coeff_mul_sq (q : ℝ) (g y : E) (hy : ‖y‖ ≤ L * ‖g‖) :
    ‖g‖ ^ 2 * coeff q g y = ⟪y, y - q • g⟫ := by
  by_cases hg : g = 0
  · have hy0 : y = 0 := by simpa [hg] using hy
    simp [hg, hy0]
  rw [coeff, mul_div_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]

theorem shifted_inner_diff_le {G Y : E} {a b : ℝ}
    (hL : 0 ≤ L) (hq : |q| ≤ 1) (hy : ‖y‖ ≤ L * ‖g‖) (hY : ‖Y‖ ≤ L * ‖G‖)
    (hg : ‖g - G‖ ≤ a) (hd : ‖y - Y‖ ≤ b) :
    |⟪y, y - q • g⟫ - ⟪Y, Y - q • G⟫| ≤
      (b * (L + 1) + L * (b + a)) * (‖g‖ + ‖G‖) := by
  have ha := (norm_nonneg _).trans hg
  have hb := (norm_nonneg _).trans hd
  have hsub : ‖(y - q • g) - (Y - q • G)‖ ≤ b + a := by
    rw [show y - q • g - (Y - q • G) = y - Y - q • (g - G) by rw [smul_sub]; abel]
    refine (norm_sub_le _ _).trans (add_le_add hd ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans (by simpa)
  refine (inner_diff_le _ _ _ _).trans ?_
  calc
    _ ≤ b * ((L + 1) * ‖g‖) + L * ‖G‖ * (b + a) :=
      add_le_add (mul_le_mul hd (shift_bound hq hy) (norm_nonneg _) hb)
        (mul_le_mul hY hsub (norm_nonneg _) (by positivity))
    _ = b * (L + 1) * ‖g‖ + L * (b + a) * ‖G‖ := by ring
    _ ≤ _ := by
      rw [add_mul (b * (L + 1))]
      gcongr <;> simp

/-- A uniform bound for the propagation of errors through the direction update. -/
theorem exists_direction_bound {B C F : ℝ}
    (hL : 0 ≤ L) (hq : |q| ≤ 1) (hB : 0 ≤ B) (hC : 0 ≤ C) (hF : 0 ≤ F) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {g d y G D Y : E} {ε : ℝ}, 0 ≤ ε →
      ‖d‖ ≤ B * ‖g‖ → ‖y‖ ≤ L * ‖g‖ → ‖Y‖ ≤ L * ‖G‖ →
      ‖g - G‖ ≤ C * ε → ‖d - D‖ ≤ C * ε → ‖y - Y‖ ≤ F * ε →
      ‖direction q g d y - direction q G D Y‖ ≤ K * ε := by
  let R := (L + 1) * L
  let S := F * (L + 1) + L * (F + C)
  have hr : 0 ≤ R := by unfold R; positivity
  have hs : 0 ≤ S := by unfold S; positivity
  refine ⟨F + B * (4 * (S + R * C)) + R * C, by positivity, ?_⟩
  intro g d y G D Y ε hε hd hy hY eg ed ey
  have hnum : |‖g‖ ^ 2 * coeff q g y - ‖G‖ ^ 2 * coeff q G Y| ≤
      S * ε * (‖g‖ + ‖G‖) := by
    rw [coeff_mul_sq _ _ _ hy, coeff_mul_sq _ _ _ hY]
    refine (shifted_inner_diff_le hL hq hy hY eg ey).trans_eq ?_
    unfold S
    ring
  have hden : |‖g‖ ^ 2 - ‖G‖ ^ 2| ≤ C * ε * (‖g‖ + ‖G‖) :=
    (sq_diff_le _ _).trans (mul_le_mul_of_nonneg_right eg (by positivity))
  have hsc := scaled_diff_le (norm_nonneg g) (norm_nonneg G) zero_lt_one
    (by positivity : 0 ≤ S * ε) (by positivity : 0 ≤ C * ε)
    (one_mul _).le (one_mul _).le (coeff_le hL hq hy) (coeff_le hL hq hY) hnum hden
  have h1 : |coeff q g y - coeff q G Y| * ‖d‖ ≤ B * (4 * (S + R * C)) * ε := by
    refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left hsc hB).trans_eq ?_
    unfold R
    ring
  have h2 : |coeff q G Y| * ‖d - D‖ ≤ R * (C * ε) :=
    mul_le_mul (coeff_le hL hq hY) ed (norm_nonneg _) hr
  rw [direction, direction, add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  rw [← neg_sub', norm_neg]
  refine (add_le_add ey ((smul_diff_le _ _ _ _).trans (add_le_add h1 h2))).trans_eq ?_
  ring

end NonlinearCG

end
