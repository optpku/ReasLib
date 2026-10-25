/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
-/
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Convex
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.Smooth
import ReasLib.Analysis.Calculus.Subdifferential.Frechet.InnerProduct
import experiment.«optlib-merge».tests.FrechetFoundationRecovery
import experiment.«optlib-merge».tests.SubgradientViewDataRecovery
noncomputable section
open Set InnerProductSpace
namespace OptlibRecovery.Frechet
open OptlibRecovery.SubgradientView
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f : E → ℝ} {x u v : E}
theorem convex_f_f_subdiff_eq_subgradient (f : E → ℝ) (x : E)
    (hconv : ConvexOn ℝ univ f) : f_subdifferential f x = SubderivAt f x := by
  rw [f_subdifferential_eq, SubderivAt_eq]
  ext u
  change toDualMap ℝ E u ∈ frechetSubdifferentialAt f x ↔
    toDualMap ℝ E u ∈ subdifferentialAt f x
  rw [hconv.frechetSubdifferentialAt_eq_subdifferentialAt]
theorem f_subdiff_neg_f_subdiff_unique (hu : u ∈ f_subdifferential f x)
    (hv : v ∈ f_subdifferential (-f) x) : u = -v := by
  rw [f_subdifferential_eq] at hu hv
  apply (toDualMap ℝ E).injective
  simpa only [map_neg] using eq_neg_of_mem_frechetSubdifferentialAt_neg hu hv
end OptlibRecovery.Frechet
