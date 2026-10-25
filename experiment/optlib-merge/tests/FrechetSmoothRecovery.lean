/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
-/
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Convex
import Mathlib.Analysis.Calculus.Gradient.Basic
import experiment.«optlib-merge».tests.FrechetBasicRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.Frechet
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f g : E → ℝ} {x u v : E}
theorem HasGradientAt_iff_f_subdiff :
    HasGradientAt f u x ↔ u ∈ f_subdifferential f x ∧ -u ∈ f_subdifferential (-f) x := by
  rw [f_subdifferential_eq, f_subdifferential_eq]
  change HasFDerivAt f (toDualMap ℝ E u) x ↔
    toDualMap ℝ E u ∈ frechetSubdifferentialAt f x ∧
    toDualMap ℝ E (-u) ∈ frechetSubdifferentialAt (-f) x
  rw [map_neg]
  exact hasFDerivAt_iff_mem_frechetSubdifferentialAt

theorem f_subdiff_gradiant (f : E → ℝ) (f' : E → E) (z : E) (hf : HasGradientAt f (f' z) z) :
    f_subdifferential f z = {f' z} := by
  rw [f_subdifferential_eq]
  ext u
  change toDualMap ℝ E u ∈ frechetSubdifferentialAt f z ↔ u = f' z
  rw [hf.hasFDerivAt.frechetSubdifferentialAt_eq_singleton]
  simpa only [mem_singleton_iff, toDual_apply_eq_toDualMap_apply] using
    (toDualMap ℝ E).injective.eq_iff

theorem f_subdiff_add_smooth (h : u ∈ f_subdifferential f x) (hg : HasGradientAt g v x) :
    u+v ∈ f_subdifferential (f+g) x := by
  rw [f_subdifferential_eq] at h ⊢
  change toDualMap ℝ E (u+v) ∈ frechetSubdifferentialAt (f+g) x
  apply hg.hasFDerivAt.mem_frechetSubdifferentialAt_add_iff.mpr
  simpa only [map_add, toDual_apply_eq_toDualMap_apply, add_sub_cancel_right] using h

theorem f_subdiff_add' (f : E → ℝ) (g : E → ℝ) (g' : E → E) (x : E)
    (hg : ∀ x₁, HasGradientAt g (g' x₁) x₁) (z : E) :
    z ∈ f_subdifferential (f+g) x ↔ ∃ zf ∈ f_subdifferential f x,
      ∃ zg ∈ f_subdifferential g x, z = zf+zg := by
  constructor
  · intro hz
    have hf : z-g' x ∈ f_subdifferential f x := by
      rw [f_subdifferential_eq] at hz ⊢
      change toDualMap ℝ E (z-g' x) ∈ frechetSubdifferentialAt f x
      have hh := (hg x).hasFDerivAt.mem_frechetSubdifferentialAt_add_iff.mp hz
      simpa only [map_sub, toDual_apply_eq_toDualMap_apply] using hh
    exact ⟨z-g' x, hf, g' x, (HasGradientAt_iff_f_subdiff.mp (hg x)).1,
      (sub_add_cancel z (g' x)).symm⟩
  · rintro ⟨zf,hf,zg,hg,hz⟩
    rw [hz]
    exact f_subdiff_add hf hg
end OptlibRecovery.Frechet
