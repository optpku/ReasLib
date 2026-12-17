/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors of the upstream formalization: Chenyi Li, Siyuan Shao, Yijie Wang,
Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Source: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34,
IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Chap04/Text_4_2_22.lean
-/

module

public import ReasLib.Analysis.Convex.UniformConvexity
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of a uniformly convex function at a minimizer

The degree-three case occurs in Nesterov, *Lectures on Convex Optimization*,
Chapter 4, §4.2. The argument works for general degrees on real normed spaces.
-/

public section

namespace HasUniformConvexityParameterOfDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p : ℕ} {f : E → ℝ} [hf : HasUniformConvexityParameterOfDegree p f]

include hf in
/-- A positive witness gives ordinary convexity, since only nonnegative
arguments of the power modulus occur in the convexity inequality. -/
theorem convexOn_univ : ConvexOn ℝ Set.univ f := by
  obtain ⟨σ, hσ, h⟩ := hf.exists_mem
  refine ⟨h.1, ?_⟩
  intro x hx y hy a b ha hb hab
  apply (h.2 hx hy ha hb hab).trans
  apply sub_le_self
  exact mul_nonneg (mul_nonneg ha hb)
    (mul_nonneg (mul_nonneg (by positivity) hσ.le) (Real.rpow_nonneg (norm_nonneg _) _))

/-- The power modulus at the supremal coefficient bounds the objective gap
from below. No differentiability assumption is needed. -/
theorem growth_of_isMinOn {x₀ x : E} (hmin : IsMinOn f Set.univ x₀) :
    uniformConvexPowerModulus (uniformConvexityParameterOfDegree f p) (p : ℝ) ‖x - x₀‖
      ≤ f x - f x₀ := by
  let c := (1 / (p : ℝ)) * Real.rpow ‖x - x₀‖ (p : ℝ)
  have hc : 0 ≤ c := mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hgap : 0 ≤ f x - f x₀ := sub_nonneg.mpr (hmin (Set.mem_univ x))
  change 1 / (p : ℝ) * uniformConvexityParameterOfDegree f p *
    Real.rpow ‖x - x₀‖ (p : ℝ) ≤ _
  rw [mul_right_comm]
  change c * uniformConvexityParameterOfDegree f p ≤ _
  rcases hc.eq_or_lt with hzero | hc
  · simpa [← hzero] using hgap
  rw [mul_comm, ← le_div_iff₀ hc]
  apply csSup_le (nonempty (p := p) (f := f))
  rintro σ ⟨hσ, hu⟩
  rw [le_div_iff₀ hc]
  by_contra! hbad
  obtain ⟨a, ha, ha1⟩ := exists_between ((div_lt_one (mul_pos hσ hc)).mpr hbad)
  have hapos : 0 ≤ a := (div_nonneg hgap (mul_pos hσ hc).le).trans ha.le
  have hstrict := (div_lt_iff₀ (mul_pos hσ hc)).mp ha
  have hj := hu.2 (Set.mem_univ x) (Set.mem_univ x₀)
    (sub_nonneg.mpr ha1.le) hapos (sub_add_cancel 1 a)
  have hlow := (hmin (Set.mem_univ _)).trans hj
  have heq : uniformConvexPowerModulus σ (p : ℝ) ‖x - x₀‖ = σ * c := by
    unfold uniformConvexPowerModulus c
    ring
  rw [heq, smul_eq_mul, smul_eq_mul] at hlow
  linarith only [hlow, mul_lt_mul_of_pos_left hstrict (sub_pos.mpr ha1)]

end HasUniformConvexityParameterOfDegree
