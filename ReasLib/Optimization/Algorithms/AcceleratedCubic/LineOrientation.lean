/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedCubic.LineTrial
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orienting a line towards a minimizer

The first-step comparison forces either a zero initial gap or a point
on the segment from the starting point to the chosen minimizer.
-/

@[expose] public section

noncomputable section

namespace AcceleratedCubic.Line

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem orient (hd : Module.finrank ℝ E = 1) (w : E) :
    ∃ u : E, ‖u‖ = 1 ∧ w = ‖w‖ • u ∧ ∀ z : E, z = ⟪u,z⟫ • u := by
  obtain ⟨v,hv,_⟩ := finrank_eq_one_iff'.mp hd
  obtain ⟨y,hy,hw⟩ : ∃ y : E, y ≠ 0 ∧ (w = 0 ∨ y = w) := by
    by_cases h : w = 0
    · exact ⟨v,hv,Or.inl h⟩
    exact ⟨w,h,Or.inr rfl⟩
  have hp := norm_pos_iff.mpr hy
  let u := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  refine ⟨u,hu,?_,?_⟩
  · rcases hw with e|e
    · simp [e]
    rw [← e,show u = ‖y‖⁻¹ • y from rfl, smul_inv_smul₀ hp.ne']
  · intro z
    have hn : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
    obtain ⟨c,rfl⟩ := exists_smul_eq_of_finrank_eq_one hd hn z
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]

theorem segment {x R L : ℝ} (hR : 0 ≤ R)
    (h : 0 < L / 4 * |x| * (R^2 - |x|^2 - |R-x|^2) + L / 2 * |x|^2 * |R-x|) :
    0 ≤ x ∧ x ≤ R := by
  constructor
  · by_contra! hx
    rw [abs_of_neg hx,abs_of_nonneg (by linarith : 0 ≤ R-x)] at h
    linarith only [h]
  · by_contra! hx
    rw [abs_of_nonneg (hR.trans hx.le),abs_of_neg (sub_neg.mpr hx)] at h
    linarith only [h]

theorem end_rate {j : ℕ} (hj : 2 ≤ j) {L R X x r : ℝ}
    (hl : 0 < L) (hR : 0 ≤ R) (h : Safe j R (X/L) x r) :
    X ≤ (8 * L * R^3) / ((j:ℝ)*(j+1)*(j+2)) := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  have he := h.bound hj hR
  rw [← mul_div_assoc,div_le_iff₀ hl,total] at he
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [he]

end AcceleratedCubic.Line
