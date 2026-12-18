/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Primal and dual bounds for entropy minimization

The exponentials of the dual terms only need to form a subprobability
measure. A relative upper bound at a feasible test point also yields an
explicit primal error without computing logarithms at that point.
-/

@[expose] public section

noncomputable section

namespace EntropyProgram


open Real

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def cost (c y : ι → ℝ) := ∑ i, y i * (c i + log (y i / ∑ j, y j))

theorem mass_pos {y : ι → ℝ} (hy : ∀ i, 0 < y i) : 0 < ∑ i, y i :=
  Finset.sum_pos (fun i _ => hy i) Finset.univ_nonempty

theorem lower {c z y : ι → ℝ} (hy : ∀ i, 0 < y i) (hz : (∑ i, exp (z i - c i)) ≤ 1) :
    (∑ i, y i * z i) ≤ cost c y := by
  let m := ∑ i, y i
  have hm := mass_pos hy
  have hb : (∑ i, y i * z i) ≤ cost c y + m * (∑ i, exp (z i - c i)) - m := by
    unfold cost
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    unfold m
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp := div_pos (hy i) hm
    have h := log_le_sub_one_of_pos (div_pos (exp_pos (z i-c i)) hp)
    rw [log_div (exp_pos _).ne' hp.ne', log_exp, div_div_eq_mul_div,
      le_sub_iff_add_le, le_div_iff₀ (hy i)] at h
    linarith only [h]
  have hl := mul_le_mul_of_nonneg_left hz hm.le
  dsimp [m] at *
  linarith only [hb,hl]

theorem upper {c z y : ι → ℝ} {δ : ℝ} (hy : ∀ i, 0 < y i)
    (h : ∀ i, y i ≤ (1+δ)*(∑ j, y j)*exp (z i-c i)) :
    cost c y ≤ (∑ i, y i * z i) + δ * ∑ i, y i := by
  unfold cost
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hm := mass_pos hy
  have hp := div_pos (hy i) hm
  have hq : y i / (∑ j, y j) / exp (z i-c i) ≤ 1+δ := by
    rw [div_le_iff₀ (exp_pos _), div_le_iff₀ hm]
    exact (h i).trans_eq (by ring)
  have hl := log_le_sub_one_of_pos (div_pos hp (exp_pos (z i-c i)))
  rw [log_div hp.ne' (exp_pos _).ne', log_exp] at hl
  have hg : c i + log (y i / ∑ j, y j) ≤ z i + δ := by linarith only [hl,hq]
  exact (mul_le_mul_of_nonneg_left hg (hy i).le).trans_eq (by ring)

end EntropyProgram
