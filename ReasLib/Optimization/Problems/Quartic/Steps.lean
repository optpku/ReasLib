/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Problems.Quartic.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-!
# Existence of exact steps and a matching lower bound on pure Newton errors
-/

@[expose] public section

noncomputable section

namespace QuarticNewton

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
         {A : E →L[ℝ] E} {σ : ℝ}


open Filter Topology

theorem line_exists (A : E →L[ℝ] E) (hσ : 0 ≤ σ) (x d : E) :
    ∃ t ∈ Set.Ici (0:ℝ), IsMinOn (fun a : ℝ => value A σ (x + a • d)) (Set.Ici 0) t := by
  by_cases hd : d = 0
  · refine ⟨0, by simp, ?_⟩
    intro t _
    change value A σ (x+(0:ℝ) • d) ≤ value A σ (x+t • d)
    simp [hd]
  have hn := norm_pos_iff.mpr hd
  let R := (‖x‖ + Real.sqrt (2 * value A σ x))/‖d‖
  have hR : 0 ≤ R := by unfold R; positivity
  let f := fun a : ℝ => value A σ (x + a • d)
  have hc : Continuous f := by
    unfold f value quadratic
    fun_prop
  have hm : 0 ∈ Set.Icc 0 R := ⟨le_rfl,hR⟩
  obtain ⟨t,ht,he⟩ := isCompact_Icc.exists_isMinOn ⟨0,hm⟩ hc.continuousOn
  refine ⟨t,ht.1,?_⟩
  intro s hs
  change 0 ≤ s at hs
  rcases le_total s R with h|h
  · exact he ⟨hs,h⟩
  change f t ≤ f s
  refine le_trans (b := f 0) (he hm) ?_
  change value A σ (x + (0:ℝ) • d) ≤ value A σ (x + s • d)
  rw [zero_smul,add_zero]
  have hl : Real.sqrt (2 * value A σ x) ≤ ‖x + s • d‖ := by
    have hg := (div_le_iff₀ hn).mp h
    have hu := norm_sub_le (x + s • d) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at hu
    linarith only [hg,hu]
  have hp := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl 2
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (value_nonneg A hσ x))] at hp
  linarith only [hp,norm_sq_le A hσ (x + s • d)]

theorem norm_hess_upper (h : A.IsPositive) (hσ : 0 ≤ σ) (x z : E) :
    ‖hess A σ x z‖ ≤ (1+3*σ*‖A‖^2*‖x‖^2)*‖z‖ := by
  have hq := positive h x
  have hq' : quadratic A x ≤ ‖x‖ * (‖A‖*‖x‖) :=
    (real_inner_le_norm x _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg _))
  have hb : ‖(σ * quadratic A x) • A z‖ ≤ σ * (‖x‖ * (‖A‖ * ‖x‖)) * (‖A‖ * ‖z‖) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq' hσ) (A.le_opNorm _) (norm_nonneg _) (by positivity)
  have hc : ‖(2*σ * inner ℝ (A x) z) • A x‖ ≤ 2*σ*(‖A‖*‖x‖*‖z‖)*(‖A‖*‖x‖) := by
    rw [norm_smul,norm_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have hi := (norm_inner_le_norm (𝕜 := ℝ) (A x) z).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) (A.le_opNorm _) (norm_nonneg _)
      (by positivity)
  rw [hess_apply]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hc).trans ?_)
  linarith only [hb]

/-- The cubic upper bound is sharp in order for a pure Newton run on a bounded set
when the quadratic form has lower bound one. -/
theorem Full.reverse {x z : E} (hz : Full A σ x z) (h : A.IsPositive) (hσ : 0 ≤ σ)
    (hA : ∀ v, ‖v‖^2 ≤ quadratic A v) :
    2 * σ * ‖x‖^3 ≤ (1 + 3*σ*‖A‖^2*‖x‖^2)*‖z‖ := by
  have hx : ‖x‖ ≤ ‖A x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
    rw [← sq]
    exact (hA x).trans (real_inner_le_norm _ _)
  have hu := norm_hess_upper h hσ x z
  have hq := positive h x
  rw [full_iff.mp hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hu
  apply le_trans _ hu
  rw [pow_succ,← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hA x) (by positivity)) hx (norm_nonneg _) (by positivity)

end QuarticNewton
