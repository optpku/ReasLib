/-
Copyright (c) 2024 Zichen Wang, Yifan Bai, Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Yifan Bai, Chenyi Li
-/
import ReasLib.Analysis.KurdykaLojasiewicz.Desingularizer
import experiment.«optlib-merge».tests.KLFoundationRecovery
noncomputable section
open Set
namespace OptlibRecovery.KL
def desingularizing_function (η : ℝ) := {φ : ℝ → ℝ |
  ConcaveOn ℝ (Ico 0 η) φ ∧ φ 0 = 0 ∧ ContDiffOn ℝ 1 φ (Ioo 0 η) ∧
    ContinuousAt φ 0 ∧ ∀ x ∈ Ioo 0 η, deriv φ x > 0}
lemma desingularizing_function_eq (η : ℝ) :
    desingularizing_function η = {φ | IsKLDesingularizer φ η} := rfl
lemma desingularizing_function_is_nonneg (φ : ℝ → ℝ) (η : ℝ)
    (h : φ ∈ desingularizing_function η) : ∀ x ∈ Ioo 0 η, φ x > 0 :=
  fun _ hx => IsKLDesingularizer.pos h hx
lemma const_mul_special_concave :
    ∀ c > 0, (fun t => c⁻¹*t) ∈ desingularizing_function (c/2) :=
  fun _ hc => IsKLDesingularizer.linear (inv_pos.mpr hc) _
end OptlibRecovery.KL
