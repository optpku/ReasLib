/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.Convex.UniformConvexity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Finite uniform convexity parameters from positive witnesses
-/

@[expose] public section

noncomputable section

namespace HasUniformConvexityParameterOfDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → ℝ} {p : ℕ} {s t : ℝ}

/-- A midpoint of two distinct points gives a finite upper bound for
all admissible positive moduli of the same degree. -/
theorem of_witness [Nontrivial E] (hp : 0 < p) (hs : 0 < s)
    (h : UniformConvexOn Set.univ (uniformConvexPowerModulus s (p:ℝ)) f) :
    HasUniformConvexityParameterOfDegree p f := by
  obtain ⟨x,y,hxy⟩ := exists_pair_ne E
  set c := 1/4 * (1/(p:ℝ)) * ‖x-y‖^(p:ℝ)
  have hc : 0 < c := by
    have ht := norm_sub_pos_iff.mpr hxy
    have hw := Real.rpow_pos_of_pos ht (p:ℝ)
    unfold c
    positivity
  refine ⟨⟨s,hs,h⟩,⟨(1/2*f x+1/2*f y-f ((1/2:ℝ) • x+(1/2:ℝ) • y))/c,?_⟩⟩
  rintro a ⟨_,ha⟩
  rw [le_div_iff₀ hc]
  have hmid := ha.2 (Set.mem_univ x) (Set.mem_univ y) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,uniformConvexPowerModulus] at hmid
  unfold c
  linarith! only [hmid]

/-- Adding a convex term preserves the modulus of the scaled uniformly convex term. -/
theorem combine_witness (hf : ConvexOn ℝ Set.univ f)
    (hg : UniformConvexOn Set.univ (uniformConvexPowerModulus s t) g)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    UniformConvexOn Set.univ (uniformConvexPowerModulus (b*s) t)
      (fun x => a*f x+b*g x) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy u v hu hv huv
  have hl := mul_le_mul_of_nonneg_left (hf.2 hx hy hu hv huv) ha
  have hr := mul_le_mul_of_nonneg_left (hg.2 hx hy hu hv huv) hb
  simp only [smul_eq_mul,uniformConvexPowerModulus] at hl hr ⊢
  linarith only [hl,hr]

theorem combine [Nontrivial E] (hp : 0 < p) (hf : ConvexOn ℝ Set.univ f)
    [hg : HasUniformConvexityParameterOfDegree p g]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasUniformConvexityParameterOfDegree p (fun x => a*f x+b*g x) := by
  obtain ⟨s,hs,h⟩ := hg.exists_mem
  exact of_witness hp (mul_pos hb hs) (combine_witness hf h ha hb.le)

end HasUniformConvexityParameterOfDegree
