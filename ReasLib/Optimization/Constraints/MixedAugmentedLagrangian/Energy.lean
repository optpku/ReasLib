/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Constraints.MixedAugmentedLagrangian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted multiplier identities for the mixed augmented Lagrangian -/

public section

noncomputable section

namespace ReasLib.Optimization.Constraints.MixedConstraintProblem

variable {n m : ℕ}

/-- Squared multiplier norm with inverse penalty weights. -/
def multiplierEnergy (lam σ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i, (lam i) ^ 2 / σ i

variable {σ τ : EuclideanSpace ℝ (Fin m)}

theorem multiplierEnergy_nonneg (lam : EuclideanSpace ℝ (Fin m)) (hσ : ∀ i, 0 < σ i) :
    0 ≤ multiplierEnergy lam σ :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hσ i).le

theorem multiplierEnergy_antitone (lam : EuclideanSpace ℝ (Fin m))
    (hσ : ∀ i, 0 < σ i) (hστ : ∀ i, σ i ≤ τ i) :
    multiplierEnergy lam τ ≤ multiplierEnergy lam σ :=
  Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (sq_nonneg _) (hσ i) (hστ i)

theorem single_le_multiplierEnergy (lam : EuclideanSpace ℝ (Fin m))
    (hσ : ∀ i, 0 < σ i) (i : Fin m) :
    (lam i) ^ 2 / σ i ≤ multiplierEnergy lam σ :=
  Finset.single_le_sum (f := fun j => (lam j) ^ 2 / σ j)
    (fun j _ => div_nonneg (sq_nonneg _) (hσ j).le) (Finset.mem_univ i)

/-- With weights held fixed the increment is exactly twice the penalty
contribution. The identity includes the clipped inequality coordinates. -/
theorem multiplierEnergy_update (P : MixedConstraintProblem n m)
    (lam : EuclideanSpace ℝ (Fin m)) (hσ : ∀ i, 0 < σ i) (x : EuclideanSpace ℝ (Fin n)) :
    multiplierEnergy (P.multiplierUpdate lam σ x) σ - multiplierEnergy lam σ =
      2 * (P.augmentedLagrangian lam σ x - P.objective x) := by
  unfold multiplierEnergy augmentedLagrangian
  rw [← Finset.sum_sub_distrib, add_sub_cancel_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs := hσ i
  rw [multiplierUpdate, PiLp.toLp_apply]
  split
  · field_simp
    ring
  · split
    · next h =>
        have hh := (lt_div_iff₀ hs).mp h
        rw [max_eq_left (sub_nonneg.mpr ((mul_comm _ _).le.trans hh.le))]
        field_simp
        ring
    · next h =>
        have hh := (div_le_iff₀ hs).mp (le_of_not_gt h)
        rw [max_eq_right (sub_nonpos.mpr (hh.trans_eq (mul_comm _ _)))]
        ring

/-- At a feasible comparison point the multiplier update cannot increase
the energy, so the augmented objective is bounded by the original one. -/
theorem augmentedLagrangian_le_objective_of_mem (P : MixedConstraintProblem n m)
    (lam : EuclideanSpace ℝ (Fin m)) (hσ : ∀ i, 0 < σ i)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P.feasibleSet) :
    P.augmentedLagrangian lam σ x ≤ P.objective x := by
  have h : multiplierEnergy (P.multiplierUpdate lam σ x) σ ≤ multiplierEnergy lam σ := by
    refine Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_right ?_ (hσ i).le
    by_cases hi : i.val < P.eqCount
    · simp [P.multiplierUpdate_apply_of_lt_eqCount lam σ x i hi, hx.1 i hi]
    rw [P.multiplierUpdate_apply_of_eqCount_le lam σ x i (le_of_not_gt hi)]
    have hpos := mul_nonneg (hσ i).le (hx.2 i (le_of_not_gt hi))
    rcases le_total (lam i - σ i * P.constraint i x) 0 with ht | ht
    · rw [max_eq_right ht, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left ht]
      exact pow_le_pow_left₀ ht (sub_le_self _ hpos) 2
  linarith only [h, P.multiplierEnergy_update lam hσ x]

/-- A large signed violation forces a large multiplier energy either
before or after the projected update, using the current weights in both terms. -/
theorem weighted_violation_sq_le_energy (P : MixedConstraintProblem n m)
    (lam : EuclideanSpace ℝ (Fin m)) (hσ : ∀ i, 0 < σ i)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    σ i * |P.constraintViolation x i| ^ 2 ≤
      2 * (multiplierEnergy lam σ + multiplierEnergy (P.multiplierUpdate lam σ x) σ) := by
  have hs := hσ i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (single_le_multiplierEnergy lam hσ i)
      (single_le_multiplierEnergy (P.multiplierUpdate lam σ x) hσ i)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [← add_div, ← mul_div_assoc, le_div_iff₀ hs, sq_abs]
  by_cases hi : i.val < P.eqCount
  · simp only [constraintViolation, multiplierUpdate, PiLp.toLp_apply, if_pos hi]
    nlinarith only [sq_nonneg (2 * lam i - σ i * P.constraint i x)]
  · simp only [constraintViolation, multiplierUpdate, PiLp.toLp_apply, if_neg hi]
    by_cases hc : 0 ≤ P.constraint i x
    · rw [min_eq_right hc]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul]
      positivity
    · rw [min_eq_left (le_of_not_ge hc)]
      rcases le_total (lam i - σ i * P.constraint i x) 0 with ht | ht
      · rw [max_eq_right ht]
        have hneg := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_ge hc)
        nlinarith only [sq_nonneg (lam i), mul_le_mul_of_nonpos_right
          (sub_nonpos.mp ht) hneg, mul_le_mul_of_nonpos_left (sub_nonpos.mp ht)
            ((sub_nonpos.mp ht).trans hneg)]
      · rw [max_eq_left ht]
        nlinarith only [sq_nonneg (2 * lam i - σ i * P.constraint i x)]

end ReasLib.Optimization.Constraints.MixedConstraintProblem
