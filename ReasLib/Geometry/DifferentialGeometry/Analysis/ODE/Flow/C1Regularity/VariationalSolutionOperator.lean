/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.ODE.Linear
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.Defs


noncomputable section


open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section IccToIciIic

variable {y : ℝ → E} {y' : E} {a b τ : ℝ}

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Ici_of_Icc
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ico a b) :
    HasDerivWithinAt y y' (Ici τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo (a - 1) b, Ioo_mem_nhds (by linarith [hτ.1]) hτ.2, ?_⟩
  intro s hs
  refine ⟨hτ.1.trans hs.2, le_of_lt hs.1.2⟩

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Iic_of_Icc
    (h : HasDerivWithinAt y y' (Icc a b) τ) (hτ : τ ∈ Ioc a b) :
    HasDerivWithinAt y y' (Iic τ) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Ioo a (b + 1), Ioo_mem_nhds hτ.1 (by linarith [hτ.2]), ?_⟩
  intro s hs
  refine ⟨le_of_lt hs.1.1, hs.2.trans hτ.2⟩

end IccToIciIic

section UniformExistence

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

theorem exists_isVariationalSolutionOn_Icc_of_short
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) :
    ∃ y : ℝ → E, IsVariationalSolutionOn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)) := by
  exact _root_.ODE.exists_linear_on_symmetric hT.le hM hMT hA_cont hA_bd δ

end UniformExistence

section GronwallBound

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem IsVariationalSolutionOn.norm_le_exp_of_mem_Icc
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    {δ : E} {y : ℝ → E}
    (hy : IsVariationalSolutionOn f α δ t₀ y (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖y t‖ ≤ ‖δ‖ * exp (M * T) := by
  intro t ht
  have hc : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨sub_le_self _ hT, le_add_of_nonneg_right hT⟩
  have htime : |t - t₀| ≤ T := abs_le.mpr (by constructor <;> linarith [ht.1, ht.2])
  have h := norm_le_gronwallBound_of_hasDerivWithinAt hc ht hy.2
    (r := ‖δ‖) (K := M) (η := 0) (by rw [hy.1])
    (fun s hs => by
      rw [add_zero]
      exact (fderiv ℝ (f s) (α s)).le_of_opNorm_le (hA_bd s hs) _)
  simpa only [gronwallBound_ε0] using
    h.trans (gronwallBound_mono (norm_nonneg _) le_rfl hM htime)

end GronwallBound

section LinearMap

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem IsVariationalSolutionOn.unique_Icc
    {T : ℝ} (hT : 0 < T)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    {δ : E} {y₁ y₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f α δ t₀ y₁ (Icc (t₀ - T) (t₀ + T)))
    (h₂ : IsVariationalSolutionOn f α δ t₀ y₂ (Icc (t₀ - T) (t₀ + T))) :
    EqOn y₁ y₂ (Icc (t₀ - T) (t₀ + T)) := by
  exact _root_.ODE.linear_unique ordConnected_Icc
    ⟨sub_le_self _ hT.le, le_add_of_nonneg_right hT.le⟩ hA_cont h₁.2 h₂.2
    (h₁.1.trans h₂.1.symm)

def variationalSolutionFun
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) :
    E → ℝ → E :=
  fun δ => (exists_isVariationalSolutionOn_Icc_of_short hT hM hMT hA_cont hA_bd δ).choose

lemma variationalSolutionFun_isSolution
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M) (δ : E) :
    IsVariationalSolutionOn f α δ t₀
      (variationalSolutionFun hT hM hMT hA_cont hA_bd δ)
      (Icc (t₀ - T) (t₀ + T)) :=
  (exists_isVariationalSolutionOn_Icc_of_short hT hM hMT hA_cont hA_bd δ).choose_spec

lemma variationalSolutionFun_linear
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (c₁ c₂ : ℝ) (δ₁ δ₂ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    variationalSolutionFun hT hM hMT hA_cont hA_bd (c₁ • δ₁ + c₂ • δ₂) t
      = c₁ • variationalSolutionFun hT hM hMT hA_cont hA_bd δ₁ t
        + c₂ • variationalSolutionFun hT hM hMT hA_cont hA_bd δ₂ t := by
  set vSolution := variationalSolutionFun hT hM hMT hA_cont hA_bd with hvSolution
  set y₁ := vSolution δ₁ with hy₁
  set y₂ := vSolution δ₂ with hy₂
  set y₁₂ := vSolution (c₁ • δ₁ + c₂ • δ₂) with hy₁₂
  have h₁ : IsVariationalSolutionOn f α δ₁ t₀ y₁ (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ₁
  have h₂ : IsVariationalSolutionOn f α δ₂ t₀ y₂ (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ₂
  have h₁₂_alt : IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀
      (fun s => c₁ • y₁ s + c₂ • y₂ s) (Icc (t₀ - T) (t₀ + T)) :=
    h₁.linear_combination (c₁ := c₁) (c₂ := c₂) h₂
  have h₁₂ : IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀ y₁₂
      (Icc (t₀ - T) (t₀ + T)) :=
    variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd (c₁ • δ₁ + c₂ • δ₂)
  exact (IsVariationalSolutionOn.unique_Icc hT hA_cont h₁₂ h₁₂_alt) ht

lemma variationalSolutionFun_norm_le
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    (δ : E) {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖variationalSolutionFun hT hM hMT hA_cont hA_bd δ t‖ ≤ exp (M * T) * ‖δ‖ := by
  have hsol := variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ
  have hbd := IsVariationalSolutionOn.norm_le_exp_of_mem_Icc
    (le_of_lt hT) hM hsol hA_bd t ht
  rw [mul_comm (‖δ‖) (exp (M * T))] at hbd
  exact hbd

def variationalLinearMapAt
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    E →L[ℝ] E := by
  let L : E →ₗ[ℝ] E :=
  { toFun := fun δ => variationalSolutionFun hT hM hMT hA_cont hA_bd δ t,
    map_add' := fun δ₁ δ₂ => by
      have h := variationalSolutionFun_linear hT hM hMT hA_cont hA_bd 1 1 δ₁ δ₂ ht
      simpa using h,
    map_smul' := fun c δ => by
      have h0 :
          variationalSolutionFun hT hM hMT hA_cont hA_bd ((0 : ℝ) • δ + (0 : ℝ) • δ) t
            = (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
              + (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t :=
        variationalSolutionFun_linear hT hM hMT hA_cont hA_bd 0 0 δ δ ht
      have h := variationalSolutionFun_linear hT hM hMT hA_cont hA_bd c 0 δ δ ht
      have h_lhs_eq : c • δ + (0 : ℝ) • δ = c • δ := by simp
      have h_rhs_eq : c • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
            + (0 : ℝ) • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t
          = c • variationalSolutionFun hT hM hMT hA_cont hA_bd δ t := by simp
      rw [h_lhs_eq] at h
      rw [h_rhs_eq] at h
      exact h }
  refine L.mkContinuous (exp (M * T)) (fun δ => ?_)
  exact variationalSolutionFun_norm_le hT hM hMT hA_cont hA_bd δ ht

@[simp]
lemma variationalLinearMapAt_apply
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ t ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f t) (α t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) (δ : E) :
    variationalLinearMapAt hT hM hMT hA_cont hA_bd ht δ
      = variationalSolutionFun hT hM hMT hA_cont hA_bd δ t := rfl

end LinearMap

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
