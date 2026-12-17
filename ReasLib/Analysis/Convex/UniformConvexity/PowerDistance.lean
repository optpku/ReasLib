/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Yu. Nesterov, Lectures on Convex Optimization, 2nd ed.,
Lemma 4.2.3, pp. 275–276.
-/

module

public import ReasLib.Analysis.Calculus.Gradient.PowerDistance
public import ReasLib.Analysis.Convex.GradientMonotonicity
public import ReasLib.Analysis.Convex.UniformConvexity.FirstOrder
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp uniform convexity of the centered power distance

The proof uses convexity of the scalar power with exponent `p - 1`. It also
covers `2 ≤ p < 3`, where the power with exponent `p - 2` is concave. Passing
to the completion for the gradient argument avoids a completeness hypothesis.
-/

public section

open UniformSpace

private theorem half_rpow_mul_sum_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 0 ≤ q) :
    ((1 / 2 : ℝ) * (a + b)) ^ q * (a + b) ≤ a ^ q * a + b ^ q * b := by
  have h := (convexOn_rpow (p := q + 1) (by linarith)).2
    (show a ∈ Set.Ici (0 : ℝ) from ha) (show b ∈ Set.Ici (0 : ℝ) from hb)
    (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
  have he (t : ℝ) (ht : 0 ≤ t) : t ^ (q + 1) = t ^ q * t := by
    rw [Real.rpow_add_of_nonneg ht hq zero_le_one, Real.rpow_one]
  simp only [smul_eq_mul, ← mul_add] at h
  rw [he _ (by positivity), he a ha, he b hb] at h
  linarith

private theorem half_rpow_mul_dist_le {a b c q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (ht : c ≤ a + b) (hq : 0 ≤ q) :
    (1 / 2 : ℝ) ^ q * c ^ (q + 2) ≤
      (a ^ q + b ^ q) * c ^ 2 / 2 + (a ^ q - b ^ q) * (a ^ 2 - b ^ 2) / 2 := by
  rw [Real.rpow_add_of_nonneg hc hq (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
  rcases (add_nonneg ha hb).eq_or_lt with hz | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    simp [ha0, hb0, hc0]
  have hdiff : 0 ≤ (a - b) * (a ^ q - b ^ q) := by
    rcases le_total b a with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.rpow_le_rpow hb h hq))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (sub_nonpos.mpr (Real.rpow_le_rpow ha h hq))
  have hgap : 0 ≤ (a + b) ^ 2 - c ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ hc ht 2)
  have hmid := half_rpow_mul_sum_le ha hb hq
  have hc' := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 1 / 2 * c)
    (mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (1 / 2 : ℝ))) hq
  rw [Real.mul_rpow (by norm_num : 0 ≤ (1 / 2 : ℝ)) hc] at hc'
  have h₁ := (mul_le_mul_of_nonneg_right hc' hs.le).trans hmid
  apply le_of_mul_le_mul_left _ (show 0 < 2 * (a + b) by positivity)
  linear_combination (2 * c ^ 2) * h₁ + mul_nonneg hdiff hgap

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℝ}

/-- Strong monotonicity with degree `p` for the power map in a real inner product space. -/
theorem inner_power_sub_power_sub_ge (hp : 2 ≤ p) (x y : F) :
    (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p ≤
      inner ℝ (‖x‖ ^ (p - 2) • x - ‖y‖ ^ (p - 2) • y) (x - y) := by
  have h := half_rpow_mul_dist_le (norm_nonneg x) (norm_nonneg y) (norm_nonneg (x - y))
    (norm_sub_le x y) (sub_nonneg.mpr hp)
  rw [sub_add_cancel] at h
  apply h.trans
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm y x]
  exact le_of_eq (by ring)

/-- The Fréchet derivative of the power distance does not require completeness. -/
theorem hasFDerivAt_powerDistance (hp : 2 ≤ p) (x₀ x : F) :
    HasFDerivAt (powerDistance p x₀)
      (‖x - x₀‖ ^ (p - 2) • innerSL ℝ (x - x₀)) x := by
  have hsub : HasFDerivAt (fun y : F ↦ y - x₀) (ContinuousLinearMap.id ℝ F) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hpow : HasFDerivAt (fun y : F ↦ ‖y - x₀‖ ^ p)
      ((p * ‖x - x₀‖ ^ (p - 2)) • innerSL ℝ (x - x₀)) x := by
    exact (hasFDerivAt_norm_rpow (x - x₀) (by linarith : 1 < p)).comp x hsub
  have hp0 : p ≠ 0 := by linarith
  have hd := hpow.const_smul (1 / p)
  rw [smul_smul, ← mul_assoc, one_div_mul_cancel hp0, one_mul] at hd
  exact hd

/-- A lower bound on the derivative difference of the centered power distance. -/
theorem powerDistance_fderiv_sub_ge (hp : 2 ≤ p) (x₀ x y : F) :
    (1 / 2 : ℝ) ^ (p - 2) * ‖x - y‖ ^ p ≤
      (fderiv ℝ (powerDistance p x₀) x - fderiv ℝ (powerDistance p x₀) y) (x - y) := by
  have h := inner_power_sub_power_sub_ge hp (x - x₀) (y - x₀)
  rw [sub_sub_sub_cancel_right, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h
  rw [(hasFDerivAt_powerDistance hp x₀ x).fderiv,
    (hasFDerivAt_powerDistance hp x₀ y).fderiv]
  exact h

private theorem uniformConvexOn_powerDistance_complete [CompleteSpace F] (hp : 2 ≤ p)
    (x₀ : F) :
    UniformConvexOn Set.univ
      (uniformConvexPowerModulus ((1 / 2 : ℝ) ^ (p - 2)) p) (powerDistance p x₀) := by
  refine UniformConvexOn.of_gradientWithin_power_monotone hp (convex_univ)
    (differentiable_powerDistance hp x₀).differentiableOn ?_
  intro x y _ _
  rw [gradientWithin_univ, (hasGradientAt_powerDistance hp x₀ x).gradient,
    (hasGradientAt_powerDistance hp x₀ y).gradient]
  simpa only [sub_sub_sub_cancel_right] using! inner_power_sub_power_sub_ge hp (x - x₀) (y - x₀)

/-- A power distance is uniformly convex with the degree-`p` power modulus. -/
theorem uniformConvexOn_powerDistance (hp : 2 ≤ p) (x₀ : F) :
    UniformConvexOn Set.univ
      (uniformConvexPowerModulus ((1 / 2 : ℝ) ^ (p - 2)) p) (powerDistance p x₀) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := (uniformConvexOn_powerDistance_complete hp (x₀ : Completion F)).2
    (Set.mem_univ (x : Completion F)) (Set.mem_univ (y : Completion F)) ha hb hab
  simpa only [powerDistance_apply, ← Completion.coe_smul, ← Completion.coe_add,
    ← Completion.coe_sub, Completion.norm_coe] using h
