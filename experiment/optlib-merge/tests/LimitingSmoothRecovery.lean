/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
-/
import ReasLib.Analysis.Calculus.Subdifferential.Limiting.InnerProduct.Smooth
import experiment.«optlib-merge».tests.FrechetSmoothRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.Frechet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem subdiff_gradient (f : E → ℝ) (f' : E → E) (hf : ∀ x₁, HasGradientAt f (f' x₁) x₁)
    (gradcon : Continuous f') (z : E) : subdifferential f z = {f' z} := by
  rw [subdifferential_eq]
  apply innerProductLimitingSubdifferentialAt_eq_singleton (hgrad := gradcon.continuousAt)
  intro y
  simpa only [toDual_apply_eq_toDualMap_apply] using (hf y).hasFDerivAt

theorem subdiff_add (f : E → ℝ) (g : E → ℝ) (g' : E → E) (x : E)
    (hg : ∀ x₁, HasGradientAt g (g' x₁) x₁) (gcon : Continuous g)
    (gradcon : Continuous g') (z : E) :
    z ∈ subdifferential (f+g) x ↔ ∃ zf ∈ subdifferential f x,
      ∃ zg ∈ subdifferential g x, z = zf+zg := by
  rw [subdifferential_eq, subdifferential_eq, subdifferential_eq]
  have hd (y : E) : HasFDerivAt g (toDualMap ℝ E (g' y)) y := by
    simpa only [toDual_apply_eq_toDualMap_apply] using (hg y).hasFDerivAt
  rw [mem_innerProductLimitingSubdifferentialAt_add_iff hd gradcon.continuousAt,
    innerProductLimitingSubdifferentialAt_eq_singleton hd gradcon.continuousAt]
  constructor
  · intro hz
    exact ⟨z-g' x,hz,g' x,mem_singleton _,(sub_add_cancel z (g' x)).symm⟩
  · rintro ⟨zf,hf,zg,hg,hz⟩
    rw [mem_singleton_iff] at hg
    simpa only [hz,hg,add_sub_cancel_right] using hf
end OptlibRecovery.Frechet
