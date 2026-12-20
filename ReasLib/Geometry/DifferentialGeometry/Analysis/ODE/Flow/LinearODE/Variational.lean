/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Analysis.ODE.Basic
import ReasLib.Analysis.Calculus.FDeriv.Prod
import ReasLib.Analysis.ODE.Linear
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section

open Set Function Filter Metric
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsVariationalSolutionOn
    (f : ℝ → E → E) (α : ℝ → E) (δ : E) (t₀ : ℝ) (y : ℝ → E) (s : Set ℝ) : Prop :=
  y t₀ = δ ∧
    ∀ t ∈ s, HasDerivWithinAt y ((fderiv ℝ (f t) (α t)) (y t)) s t

def IsVariationalSolution
    (f : ℝ → E → E) (α : ℝ → E) (δ : E) (t₀ : ℝ) (y : ℝ → E) : Prop :=
  y t₀ = δ ∧
    ∀ t : ℝ, HasDerivAt y ((fderiv ℝ (f t) (α t)) (y t)) t

namespace IsVariationalSolutionOn

variable {f : ℝ → E → E} {α : ℝ → E} {δ : E} {t₀ : ℝ} {y : ℝ → E} {s : Set ℝ}

lemma initial (hy : IsVariationalSolutionOn f α δ t₀ y s) : y t₀ = δ := hy.1

lemma hasDerivWithinAt (hy : IsVariationalSolutionOn f α δ t₀ y s) :
    ∀ t ∈ s, HasDerivWithinAt y ((fderiv ℝ (f t) (α t)) (y t)) s t := hy.2

lemma mono {s' : Set ℝ} (hy : IsVariationalSolutionOn f α δ t₀ y s) (hs : s' ⊆ s) :
    IsVariationalSolutionOn f α δ t₀ y s' :=
  ⟨hy.1, fun t ht => (hy.2 t (hs ht)).mono hs⟩

lemma continuousOn (hy : IsVariationalSolutionOn f α δ t₀ y s) : ContinuousOn y s :=
  fun t ht => (hy.2 t ht).continuousWithinAt

lemma hasDerivAt_of_isOpen (hy : IsVariationalSolutionOn f α δ t₀ y s) (hs : IsOpen s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt y ((fderiv ℝ (f t) (α t)) (y t)) t :=
  (hy.2 t ht).hasDerivAt (hs.mem_nhds ht)

end IsVariationalSolutionOn

namespace IsVariationalSolution

variable {f : ℝ → E → E} {α : ℝ → E} {δ : E} {t₀ : ℝ} {y : ℝ → E}

lemma initial (hy : IsVariationalSolution f α δ t₀ y) : y t₀ = δ := hy.1

lemma hasDerivAt (hy : IsVariationalSolution f α δ t₀ y) :
    ∀ t : ℝ, HasDerivAt y ((fderiv ℝ (f t) (α t)) (y t)) t := hy.2

lemma toIsVariationalSolutionOn (hy : IsVariationalSolution f α δ t₀ y) (s : Set ℝ) :
    IsVariationalSolutionOn f α δ t₀ y s :=
  ⟨hy.1, fun t _ => (hy.2 t).hasDerivWithinAt⟩

lemma continuous (hy : IsVariationalSolution f α δ t₀ y) : Continuous y :=
  continuous_iff_continuousAt.mpr (fun t => (hy.2 t).continuousAt)

end IsVariationalSolution

section Linearization

variable {f : ℝ → E → E} {α : ℝ → E} {s : Set ℝ} {u : Set E}

lemma fderiv_eq_comp_inr {f : ℝ → E → E} {p : ℝ × E}
    (hdiff_joint : DifferentiableAt ℝ (uncurry f) p) :
    fderiv ℝ (f p.1) p.2
      = (fderiv ℝ (uncurry f) p).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  exact hdiff_joint.fderiv_prodMk_right

lemma continuousOn_partialFDeriv_uncurry
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u) :
    ContinuousOn (fun p : ℝ × E => fderiv ℝ (f p.1) p.2) (s ×ˢ u) := by
  exact (hf.fderiv_prodMk_right (k := 0) (hs.prod hu) (by simp)).continuousOn

lemma continuousOn_fderiv_along_curve
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u)
    (hα : ContinuousOn α s) (hmem : ∀ t ∈ s, α t ∈ u) :
    ContinuousOn (fun t => fderiv ℝ (f t) (α t)) s := by
  have hpartial := continuousOn_partialFDeriv_uncurry hf hs hu
  have hcont_curve : ContinuousOn (fun t : ℝ => (t, α t)) s :=
    continuousOn_id.prodMk hα
  have hmaps : MapsTo (fun t : ℝ => (t, α t)) s (s ×ˢ u) := fun t ht => ⟨ht, hmem t ht⟩
  exact hpartial.comp hcont_curve hmaps

lemma exists_bound_fderiv_along_curve_Icc {tmin tmax : ℝ}
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u)
    (hα : ContinuousOn α s) (hmem : ∀ t ∈ s, α t ∈ u)
    (hsub : Icc tmin tmax ⊆ s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc tmin tmax, ‖fderiv ℝ (f t) (α t)‖ ≤ M := by
  rcases le_or_gt tmin tmax with hle | hlt
  · have hcont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) s :=
      continuousOn_fderiv_along_curve hf hs hu hα hmem
    have hcont' : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Icc tmin tmax) :=
      hcont.mono hsub
    have hcont_norm : ContinuousOn (fun t => ‖fderiv ℝ (f t) (α t)‖) (Icc tmin tmax) :=
      continuous_norm.comp_continuousOn hcont'
    have hcpt : IsCompact (Icc tmin tmax) := isCompact_Icc
    have hne : (Icc tmin tmax).Nonempty := ⟨tmin, left_mem_Icc.mpr hle⟩
    rcases hcpt.exists_isMaxOn hne hcont_norm with ⟨t₁, _, ht₁_max⟩
    exact ⟨‖fderiv ℝ (f t₁) (α t₁)‖, norm_nonneg _, fun t ht => ht₁_max ht⟩
  · refine ⟨0, le_rfl, fun t ht => ?_⟩
    exact absurd (lt_of_le_of_lt ht.1 (lt_of_le_of_lt ht.2 hlt)) (lt_irrefl _)

end Linearization

section Uniqueness

variable {f : ℝ → E → E} {α : ℝ → E} {δ : E} {t₀ : ℝ}

theorem IsVariationalSolutionOn.unique_Ioo {a b : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {y₁ y₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f α δ t₀ y₁ (Ioo a b))
    (h₂ : IsVariationalSolutionOn f α δ t₀ y₂ (Ioo a b))
    (hcont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) (Ioo a b)) :
    EqOn y₁ y₂ (Ioo a b) := by
  exact _root_.ODE.linear_unique ordConnected_Ioo ht₀ hcont h₁.2 h₂.2
    (h₁.1.trans h₂.1.symm)

end Uniqueness

section Existence

variable [CompleteSpace E]

theorem exists_isVariationalSolutionOn_Ioo_local
    {f : ℝ → E → E} {α : ℝ → E} {s : Set ℝ} {u : Set E}
    (hf : ContDiffOn ℝ 1 (uncurry f) (s ×ˢ u)) (hs : IsOpen s) (hu : IsOpen u)
    (hα : ContinuousOn α s) (hmem : ∀ t ∈ s, α t ∈ u)
    (t₀ : ℝ) (ht₀ : t₀ ∈ s) (δ : E) :
    ∃ ε : ℝ, 0 < ε ∧ Ioo (t₀ - ε) (t₀ + ε) ⊆ s ∧
      ∃ y : ℝ → E, IsVariationalSolutionOn f α δ t₀ y (Ioo (t₀ - ε) (t₀ + ε)) := by
  have hA_cont : ContinuousOn (fun t => fderiv ℝ (f t) (α t)) s :=
    continuousOn_fderiv_along_curve hf hs hu hα hmem
  obtain ⟨ε, hε, hsub, hlocal⟩ := _root_.ODE.exists_linear_local hs hA_cont ht₀
  obtain ⟨y, hi, hd⟩ := hlocal t₀ ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩ δ
  exact ⟨ε, hε, hsub, y, hi, fun t ht => (hd t ht).hasDerivWithinAt⟩

end Existence

section Linearity

variable {f : ℝ → E → E} {α : ℝ → E} {t₀ : ℝ}

theorem IsVariationalSolutionOn.linear_combination
    {δ₁ δ₂ : E} {c₁ c₂ : ℝ} {y₁ y₂ : ℝ → E} {s : Set ℝ}
    (h₁ : IsVariationalSolutionOn f α δ₁ t₀ y₁ s)
    (h₂ : IsVariationalSolutionOn f α δ₂ t₀ y₂ s) :
    IsVariationalSolutionOn f α (c₁ • δ₁ + c₂ • δ₂) t₀
      (fun t => c₁ • y₁ t + c₂ • y₂ t) s := by
  refine ⟨?_, ?_⟩
  · simp [h₁.1, h₂.1]
  · intro t ht
    have hd₁ := h₁.2 t ht
    have hd₂ := h₂.2 t ht
    have hd_sum : HasDerivWithinAt (fun t => c₁ • y₁ t + c₂ • y₂ t)
        (c₁ • ((fderiv ℝ (f t) (α t)) (y₁ t)) + c₂ • ((fderiv ℝ (f t) (α t)) (y₂ t))) s t :=
      (hd₁.const_smul c₁).add (hd₂.const_smul c₂)
    have hlin :
        (fderiv ℝ (f t) (α t)) (c₁ • y₁ t + c₂ • y₂ t)
          = c₁ • ((fderiv ℝ (f t) (α t)) (y₁ t))
              + c₂ • ((fderiv ℝ (f t) (α t)) (y₂ t)) := by
      simp [map_add]
    rw [hlin]
    exact hd_sum

theorem IsVariationalSolutionOn.const_smul
    {δ : E} {c : ℝ} {y : ℝ → E} {s : Set ℝ}
    (h : IsVariationalSolutionOn f α δ t₀ y s) :
    IsVariationalSolutionOn f α (c • δ) t₀ (fun t => c • y t) s := by
  have h₂ : IsVariationalSolutionOn f α (0 : E) t₀ (fun _ => (0 : E)) s := by
    refine ⟨by simp, ?_⟩
    intro t _
    have hz : ((fderiv ℝ (f t) (α t)) (0 : E)) = 0 := by simp
    rw [hz]
    exact hasDerivWithinAt_const t s (0 : E)
  have hcomb := h.linear_combination (c₁ := c) (c₂ := 0) h₂
  simpa using hcomb

theorem IsVariationalSolutionOn.add
    {δ₁ δ₂ : E} {y₁ y₂ : ℝ → E} {s : Set ℝ}
    (h₁ : IsVariationalSolutionOn f α δ₁ t₀ y₁ s)
    (h₂ : IsVariationalSolutionOn f α δ₂ t₀ y₂ s) :
    IsVariationalSolutionOn f α (δ₁ + δ₂) t₀ (fun t => y₁ t + y₂ t) s := by
  have hcomb := h₁.linear_combination (c₁ := 1) (c₂ := 1) h₂
  simpa using hcomb

theorem IsVariationalSolutionOn.zero
    {s : Set ℝ} :
    IsVariationalSolutionOn f α (0 : E) t₀ (fun _ => (0 : E)) s := by
  refine ⟨by simp, ?_⟩
  intro t _
  have hz : ((fderiv ℝ (f t) (α t)) (0 : E)) = 0 := by simp
  rw [hz]
  exact hasDerivWithinAt_const t s (0 : E)

end Linearity

end ODE
end Analysis
end DifferentialGeometry

end
