/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
-/
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Defs
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.LiminfLimsup
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.Frechet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x u : E}
def differential_fun (x : E) (f : E → ℝ) (u : E) :=
  fun y => Real.toEReal ((f y-f x-inner ℝ u (y-x))/‖y-x‖)
def f_subdifferential (f : E → ℝ) (x : E) : Set E :=
  {v | 0 ≤ liminf (differential_fun x f v) (𝓝[≠] x)}

-- A complete EReal order argument, including a bottom punctured-neighborhood filter.
lemma source_liminf_iff_epsilon : u ∈ f_subdifferential f x ↔
    ∀ ε > 0, ∀ᶠ y in 𝓝 x, -ε*‖y-x‖ ≤ f y-f x-inner ℝ u (y-x) := by
  have h0 : (∀ ε > 0, ∀ᶠ y in 𝓝[≠] x, -ε*‖y-x‖ < f y-f x-inner ℝ u (y-x)) ↔
      ∀ ε > 0, ∀ᶠ y in 𝓝 x, -ε*‖y-x‖ ≤ f y-f x-inner ℝ u (y-x) := by
    constructor
    · intro h ε hε
      have he := h ε hε
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [he] with y hy
      by_cases hyx : y = x
      · subst y; simp
      · exact (hy hyx).le
    · intro h ε hε
      have he := h (ε/2) (half_pos hε)
      rw [eventually_nhdsWithin_iff]
      filter_upwards [he] with y hy hyx
      have hp : 0 < ε*‖y-x‖ := mul_pos hε (norm_sub_pos_iff.mpr hyx)
      linarith
  rw [←h0]
  change (0 : EReal) ≤ liminf (differential_fun x f u) (𝓝[≠] x) ↔ _
  rw [Filter.le_liminf_iff]
  constructor
  · intro h ε hε
    have he := h ((-ε : ℝ) : EReal) (by exact_mod_cast neg_neg_of_pos hε)
    rw [eventually_nhdsWithin_iff] at he ⊢
    filter_upwards [he] with y hy hyx
    have ht : -ε < (f y-f x-inner ℝ u (y-x))/‖y-x‖ :=
      EReal.coe_lt_coe_iff.mp (hy hyx)
    exact (lt_div_iff₀ (norm_sub_pos_iff.mpr hyx)).mp ht
  · intro h b hb
    obtain ⟨r, hbr, hr⟩ := EReal.exists_between_coe_real hb
    have hr0 : r < 0 := by exact_mod_cast hr
    have he := h (-r) (neg_pos.mpr hr0)
    rw [eventually_nhdsWithin_iff] at he ⊢
    filter_upwards [he] with y hy hyx
    have ht : r < (f y-f x-inner ℝ u (y-x))/‖y-x‖ := by
      apply (lt_div_iff₀ (norm_sub_pos_iff.mpr hyx)).mpr
      simpa only [neg_neg] using hy hyx
    exact hbr.trans (EReal.coe_lt_coe_iff.mpr ht)

lemma f_subdifferential_eq (f : E → ℝ) (x : E) :
    f_subdifferential f x = innerProductFrechetSubdifferentialAt f x := by
  ext u
  exact source_liminf_iff_epsilon.trans mem_innerProductFrechetSubdifferentialAt_iff.symm

theorem has_f_subdiff_iff : u ∈ f_subdifferential f x ↔
    ∀ ε > 0, ∀ᶠ y in 𝓝 x, f y-f x-inner ℝ u (y-x) ≥ -ε*‖y-x‖ := by
  rw [f_subdifferential_eq]
  exact mem_innerProductFrechetSubdifferentialAt_iff
end OptlibRecovery.Frechet
