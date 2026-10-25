/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
-/
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Basic
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Basic
import experiment.«optlib-merge».tests.FrechetFoundationRecovery
noncomputable section
open Set Filter Topology InnerProductSpace
namespace OptlibRecovery.Frechet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f g : E → ℝ} {x u v : E} {c : ℝ}
-- Exact original vector witnesses, including its original placement of Tendsto under forall n.
def subdifferential (f : E → ℝ) (x : E) : Set E :=
  {v₀ | ∃ u : ℕ → E, Tendsto u atTop (𝓝 x) ∧ Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) ∧
    (∃ v : ℕ → E, ∀ n, v n ∈ f_subdifferential f (u n) ∧ Tendsto v atTop (𝓝 v₀))}
def active_domain (f : E → ℝ) : Set E := {x | subdifferential f x ≠ ∅}
def critial_point (f : E → ℝ) : Set E := {x | 0 ∈ subdifferential f x}

lemma subdifferential_eq (f : E → ℝ) (x : E) :
    subdifferential f x = innerProductLimitingSubdifferentialAt f x := by
  ext z
  constructor
  · rintro ⟨a, ha, hfa, b, hb⟩
    exact ⟨a, ha, hfa, b, (hb 0).2, fun n => by simpa only [f_subdifferential_eq] using (hb n).1⟩
  · rintro ⟨a, ha, hfa, b, hb, hmem⟩
    exact ⟨a, ha, hfa, b, fun n => ⟨by simpa only [f_subdifferential_eq] using hmem n, hb⟩⟩

theorem subdifferential_subset (f : E → ℝ) (x : E) :
    f_subdifferential f x ⊆ subdifferential f x := by
  simpa only [f_subdifferential_eq, subdifferential_eq] using
    innerProductFrechetSubdifferentialAt_subset_limiting f x

theorem f_subdiff_add (hf : u ∈ f_subdifferential f x) (hg : v ∈ f_subdifferential g x) :
    u+v ∈ f_subdifferential (f+g) x := by
  rw [f_subdifferential_eq] at hf hg ⊢
  change toDualMap ℝ E (u+v) ∈ frechetSubdifferentialAt (f+g) x
  rw [map_add]
  exact add_mem_frechetSubdifferentialAt hf hg

theorem f_subdiff_smul (h : u ∈ f_subdifferential (c • f) x) (cpos : 0 < c) :
    c⁻¹ • u ∈ f_subdifferential f x := by
  rw [f_subdifferential_eq] at h ⊢
  change toDualMap ℝ E (c⁻¹ • u) ∈ frechetSubdifferentialAt f x
  have hh := smul_mem_frechetSubdifferentialAt h (inv_nonneg.mpr cpos.le)
  simpa only [smul_smul, inv_mul_cancel₀ cpos.ne', one_smul, map_smul, star_trivial] using hh

theorem first_order_optimality_condition (f : E → ℝ) (x₀ : E) (hx : IsLocalMin f x₀) :
    (0 : E) ∈ f_subdifferential f x₀ := by
  rw [f_subdifferential_eq]
  change toDualMap ℝ E 0 ∈ frechetSubdifferentialAt f x₀
  simpa only [map_zero] using hx.zero_mem_frechetSubdifferentialAt

theorem first_order_optimality_condition' (f : E → ℝ) (x₀ : E) (hx : IsLocalMin f x₀) :
    (0 : E) ∈ subdifferential f x₀ :=
  subdifferential_subset f x₀ (first_order_optimality_condition f x₀ hx)
end OptlibRecovery.Frechet
