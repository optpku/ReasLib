/-
Copyright (c) 2024 Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anqing Shen, Yifan Bai, Chenyi Li, Zaiwen Wen
-/
import ReasLib.Optimization.Proximal.Nonconvex
import experiment.«optlib-merge».tests.FrechetBasicRecovery
import experiment.«optlib-merge».tests.ProxViewsDataRecovery
noncomputable section
open Set
namespace OptlibRecovery.Frechet
open OptlibRecovery.ProxViews
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [hcomplete : CompleteSpace E]
variable {f : E → ℝ} {x y u : E} {c : ℝ}
include hcomplete in
lemma f_subdiff_prox (h : prox_prop f y x) : y-x ∈ f_subdifferential f x := by
  rw [f_subdifferential_eq]
  exact sub_mem_innerProductFrechetSubdifferentialAt_of_mem_prox ((prox_prop_iff f y x).mp h)

lemma f_subdiff_smul_prox (h : prox_prop (c • f) u x) (cpos : 0 < c) :
    c⁻¹ • (u-x) ∈ f_subdifferential f x := f_subdiff_smul (f_subdiff_prox h) cpos

include hcomplete in
 theorem rela_proximal_operator_partial (f : E → ℝ) (x : E) (u : E) :
    u ∈ prox_set f x → x-u ∈ subdifferential f u := by
  intro h
  exact subdifferential_subset f u (f_subdiff_prox h)
end OptlibRecovery.Frechet
