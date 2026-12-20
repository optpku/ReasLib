/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Calculus.IntervalExtension
import ReasLib.Analysis.ODE.Linear
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.MeanValue
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.PicardIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.C1Regularity.FrechetDerivative

open Set Function Filter Metric Asymptotics Real MeasureTheory
open scoped Topology NNReal

namespace DifferentialGeometry.Analysis.ODE


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Ici_zero_of_Icc {y : ℝ → E} {y' : E} {b τ : ℝ}
    (h : HasDerivWithinAt y y' (Icc (0 : ℝ) b) τ) (hτ : τ ∈ Ico (0 : ℝ) b) :
    HasDerivWithinAt y y' (Ici (0 : ℝ)) τ := by
  apply h.mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Iio b, Iio_mem_nhds hτ.2, ?_⟩
  intro s hs
  exact ⟨hs.2, le_of_lt hs.1⟩

theorem forward_picard_solution_from_zero
    {f : ℝ → E → E} {x₀ : E} {a r L K : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hlip : ∀ t ∈ Icc (0 : ℝ) δ, LipschitzOnWith K (f t) (closedBall x₀ a))
    (hcont : ∀ x ∈ closedBall x₀ a, ContinuousOn (f · x) (Icc (0 : ℝ) δ))
    (hnorm : ∀ t ∈ Icc (0 : ℝ) δ, ∀ x ∈ closedBall x₀ a, ‖f t x‖ ≤ L)
    (hmul : (L : ℝ) * δ ≤ (a : ℝ) - r)
    {x : E} (hx : x ∈ closedBall x₀ r) :
    ∃ γ : ℝ → E, γ 0 = x ∧ ContinuousOn γ (Icc (0 : ℝ) δ) ∧
      ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt γ (f t (γ t)) (Ici (0 : ℝ)) t := by
  have h0le : (0 : ℝ) ≤ δ := le_of_lt hδ
  set t₀ : Icc (0 : ℝ) δ := ⟨0, ⟨le_rfl, h0le⟩⟩ with ht₀_def
  have hPL : IsPicardLindelof f t₀ x₀ a r L K := by
    refine
      { lipschitzOnWith := ?_
        continuousOn := ?_
        norm_le := ?_
        mul_max_le := ?_ }
    · exact hlip
    · exact hcont
    · exact hnorm
    · have hmax : max (δ - (t₀ : ℝ)) ((t₀ : ℝ) - 0) = δ := by
        have h1 : (t₀ : ℝ) = 0 := rfl
        rw [h1]; simp [h0le]
      rw [hmax]; exact hmul
  obtain ⟨γ, hγ0, hγd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt hx
  refine ⟨γ, ?_, ?_, ?_⟩
  · have : γ (t₀ : ℝ) = x := hγ0
    simpa [ht₀_def] using this
  · exact fun t ht => (hγd t ht).continuousWithinAt
  · intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) δ := ⟨ht.1, le_of_lt ht.2⟩
    exact hasDerivWithinAt_Ici_zero_of_Icc (hγd t htIcc) ht

theorem forward_field_ftc_from_zero
    {γ : ℝ → E} {f : ℝ → E → E} {δ : ℝ}
    (hγcont : ContinuousOn γ (Icc 0 δ))
    (hγderiv : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt γ (f t (γ t)) (Ici (0 : ℝ)) t)
    (hfcont : ContinuousOn (fun r : ℝ => f r (γ r)) (Icc 0 δ)) :
    ∀ s ∈ Icc (0 : ℝ) δ, γ s = γ 0 + ∫ r in (0 : ℝ)..s, f r (γ r) :=
  ode_field_ftc_integral hγcont hγderiv hfcont

theorem forward_variational_solution_from_zero
    {A : ℝ → (E →L[ℝ] E)} {M : ℝ} {δ : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1)
    (hAcont : ContinuousOn A (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M)
    (J₀ : E) :
    ∃ J : ℝ → E, J 0 = J₀ ∧ ContinuousOn J (Icc (0 : ℝ) δ) ∧
      ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt J ((A t) (J t)) (Ici (0 : ℝ)) t := by
  obtain ⟨J, hi, hd⟩ := _root_.ODE.exists_linear_on_Icc_of_short
    (left_mem_Icc.mpr hδ.le) hM (by simpa [max_eq_left hδ.le] using hMδ) hAcont hAbd J₀
  exact ⟨J, hi, fun t ht => (hd t ht).continuousWithinAt, fun t ht =>
    hasDerivWithinAt_Ici_zero_of_Icc (hd t (Ico_subset_Icc_self ht)) ht⟩

omit [CompleteSpace E] in
theorem forward_variational_gronwall_bound
    {A : ℝ → (E →L[ℝ] E)} {J : ℝ → E} {M δ : ℝ} (hM : 0 ≤ M)
    (hJcont : ContinuousOn J (Icc (0 : ℝ) δ))
    (hJderiv : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt J ((A t) (J t)) (Ici t) t)
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M)
    {J₀ : E} (hJ0 : J 0 = J₀) :
    ∀ t ∈ Icc (0 : ℝ) δ, ‖J t‖ ≤ ‖J₀‖ * exp (M * δ) := by
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (K := M) (ε := 0)
    hJcont hJderiv (le_rfl : ‖J 0‖ ≤ ‖J 0‖) (fun s hs => by
      rw [add_zero]
      exact (A s).le_of_opNorm_le (hAbd s (Ico_subset_Icc_self hs)) _) t ht
  rw [sub_zero, gronwallBound_ε0, hJ0] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ht.2 hM)) (norm_nonneg _))

omit [CompleteSpace E] in
theorem forward_variational_unique
    {A : ℝ → (E →L[ℝ] E)} {J₁ J₂ : ℝ → E} {M δ : ℝ} (hM : 0 ≤ M)
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M)
    (hJ₁cont : ContinuousOn J₁ (Icc (0 : ℝ) δ))
    (hJ₁deriv : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt J₁ ((A t) (J₁ t)) (Ici t) t)
    (hJ₂cont : ContinuousOn J₂ (Icc (0 : ℝ) δ))
    (hJ₂deriv : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt J₂ ((A t) (J₂ t)) (Ici t) t)
    (hinit : J₁ 0 = J₂ 0) :
    EqOn J₁ J₂ (Icc (0 : ℝ) δ) := by
  set v : ℝ → E → E := fun t y => (A t) y with hv_def
  set KN : ℝ≥0 := ⟨M, hM⟩ with hKN_def
  have hv_lip : ∀ t ∈ Ico (0 : ℝ) δ, LipschitzOnWith KN (v t) (univ : Set E) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) δ := ⟨ht.1, le_of_lt ht.2⟩
    have hlip : LipschitzWith KN (A t) := (A t).lipschitzWith_of_opNorm_le (hAbd t ht')
    exact hlip.lipschitzOnWith (s := (univ : Set E))
  exact ODE_solution_unique_of_mem_Icc_right hv_lip
    hJ₁cont (fun t ht => hJ₁deriv t ht) (fun t _ => mem_univ _)
    hJ₂cont (fun t ht => hJ₂deriv t ht) (fun t _ => mem_univ _) hinit

omit [CompleteSpace E] in
theorem forward_orbit_dist_le
    {f : ℝ → E → E} {γ₁ γ₂ : ℝ → E} {S : Set E} {K : ℝ≥0} {δ : ℝ}
    (hlip : ∀ t ∈ Ico (0 : ℝ) δ, LipschitzOnWith K (f t) S)
    (hγ₁cont : ContinuousOn γ₁ (Icc (0 : ℝ) δ))
    (hγ₁deriv : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt γ₁ (f t (γ₁ t)) (Ici t) t)
    (hγ₁mem : ∀ t ∈ Ico (0 : ℝ) δ, γ₁ t ∈ S)
    (hγ₂cont : ContinuousOn γ₂ (Icc (0 : ℝ) δ))
    (hγ₂deriv : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt γ₂ (f t (γ₂ t)) (Ici t) t)
    (hγ₂mem : ∀ t ∈ Ico (0 : ℝ) δ, γ₂ t ∈ S) :
    ∀ t ∈ Icc (0 : ℝ) δ, dist (γ₁ t) (γ₂ t) ≤ dist (γ₁ 0) (γ₂ 0) * exp (K * t) := by
  intro t ht
  have h := dist_le_of_trajectories_ODE_of_mem
    (v := f) (s := fun _ => S) (K := K) (f := γ₁) (g := γ₂)
    hlip hγ₁cont hγ₁deriv hγ₁mem hγ₂cont hγ₂deriv hγ₂mem (le_refl _) t ht
  simpa [sub_zero] using h

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem forward_flow_jointContinuousOn
    {Φ : E → ℝ → E} {x₀ : E} {r : ℝ} {K : ℝ≥0} {δ : ℝ}
    (hcont_t : ∀ x ∈ closedBall x₀ r, ContinuousOn (fun s : ℝ => Φ x s) (Icc (0 : ℝ) δ))
    (hlip_x : ∀ s ∈ Icc (0 : ℝ) δ, LipschitzOnWith K (fun x : E => Φ x s) (closedBall x₀ r)) :
    ContinuousOn (fun p : E × ℝ => Φ p.1 p.2) (closedBall x₀ r ×ˢ Icc (0 : ℝ) δ) :=
  continuousOn_prod_of_continuousOn_lipschitzOnWith
    (fun p : E × ℝ => Φ p.1 p.2) K hcont_t hlip_x

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem forward_orbit_jointContinuousAt_zero
    {Φ : E → ℝ → E} {x₀ : E} {r : ℝ} {K : ℝ≥0} {δ : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hcont_t : ∀ x ∈ closedBall x₀ r, ContinuousOn (fun s : ℝ => Φ x s) (Icc (0 : ℝ) δ))
    (hlip_x : ∀ s ∈ Icc (0 : ℝ) δ, LipschitzOnWith K (fun x : E => Φ x s) (closedBall x₀ r)) :
    ContinuousWithinAt (fun p : E × ℝ => Φ p.1 p.2)
      (closedBall x₀ r ×ˢ Icc (0 : ℝ) δ) (x₀, 0) := by
  have hjoint := forward_flow_jointContinuousOn hcont_t hlip_x
  have hmem : ((x₀, 0) : E × ℝ) ∈ closedBall x₀ r ×ˢ Icc (0 : ℝ) δ :=
    ⟨Metric.mem_closedBall_self hr, ⟨le_rfl, hδ⟩⟩
  exact hjoint (x₀, 0) hmem

section Operator

variable {A : ℝ → (E →L[ℝ] E)} {M δ : ℝ}

omit [CompleteSpace E] in
lemma hasDerivWithinAt_Ici_of_Ici_zero {y : ℝ → E} {y' : E} {τ : ℝ}
    (h : HasDerivWithinAt y y' (Ici (0 : ℝ)) τ) (hτ : 0 ≤ τ) :
    HasDerivWithinAt y y' (Ici τ) τ :=
  h.mono (fun _ hs => le_trans hτ hs)

noncomputable def fwdVariationalSolutionFun
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1)
    (hAcont : ContinuousOn A (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M) :
    E → ℝ → E :=
  fun J₀ => (forward_variational_solution_from_zero hδ hM hMδ hAcont hAbd J₀).choose

lemma fwdVariationalSolutionFun_spec
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1)
    (hAcont : ContinuousOn A (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M) (J₀ : E) :
    (fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀) 0 = J₀ ∧
      ContinuousOn (fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀) (Icc (0 : ℝ) δ) ∧
      ∀ t ∈ Ico (0 : ℝ) δ,
        HasDerivWithinAt (fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀)
          ((A t) ((fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀) t)) (Ici (0 : ℝ)) t :=
  (forward_variational_solution_from_zero hδ hM hMδ hAcont hAbd J₀).choose_spec

lemma fwdVariationalSolutionFun_linear
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1)
    (hAcont : ContinuousOn A (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M)
    (c₁ c₂ : ℝ) (J₁ J₂ : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) :
    fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd (c₁ • J₁ + c₂ • J₂) t
      = c₁ • fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₁ t
        + c₂ • fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₂ t := by
  set F := fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd with hF
  obtain ⟨h1_0, h1_cont, h1_d⟩ := fwdVariationalSolutionFun_spec hδ hM hMδ hAcont hAbd J₁
  obtain ⟨h2_0, h2_cont, h2_d⟩ := fwdVariationalSolutionFun_spec hδ hM hMδ hAcont hAbd J₂
  obtain ⟨h12_0, h12_cont, h12_d⟩ :=
    fwdVariationalSolutionFun_spec hδ hM hMδ hAcont hAbd (c₁ • J₁ + c₂ • J₂)
  set L : ℝ → E := fun s => c₁ • F J₁ s + c₂ • F J₂ s with hL
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) δ) :=
    (h1_cont.const_smul c₁).add (h2_cont.const_smul c₂)
  have hL_deriv : ∀ t ∈ Ico (0 : ℝ) δ, HasDerivWithinAt L ((A t) (L t)) (Ici t) t := by
    intro t ht
    have hd1 := hasDerivWithinAt_Ici_of_Ici_zero (h1_d t ht) ht.1
    have hd2 := hasDerivWithinAt_Ici_of_Ici_zero (h2_d t ht) ht.1
    have hcomb := (hd1.const_smul c₁).add (hd2.const_smul c₂)
    have heq : c₁ • (A t) (F J₁ t) + c₂ • (A t) (F J₂ t) = (A t) (L t) := by
      rw [hL]; simp only; rw [map_add, map_smul, map_smul]
    rw [heq] at hcomb
    exact hcomb
  have h12_d' : ∀ t ∈ Ico (0 : ℝ) δ,
      HasDerivWithinAt (F (c₁ • J₁ + c₂ • J₂))
        ((A t) (F (c₁ • J₁ + c₂ • J₂) t)) (Ici t) t :=
    fun t ht => hasDerivWithinAt_Ici_of_Ici_zero (h12_d t ht) ht.1
  have hL_initial : L 0 = c₁ • J₁ + c₂ • J₂ := by
    change c₁ • F J₁ 0 + c₂ • F J₂ 0 = c₁ • J₁ + c₂ • J₂
    rw [hF, h1_0, h2_0]
  have hinit :
      fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd (c₁ • J₁ + c₂ • J₂) 0 = L 0 := by
    rw [h12_0, hL_initial]
  exact (forward_variational_unique hM hAbd h12_cont h12_d' hL_cont hL_deriv hinit) ht

lemma fwdVariationalSolutionFun_norm_le
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1)
    (hAcont : ContinuousOn A (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M)
    (J₀ : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) :
    ‖fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀ t‖ ≤ exp (M * δ) * ‖J₀‖ := by
  obtain ⟨h0, hcont, hd⟩ := fwdVariationalSolutionFun_spec hδ hM hMδ hAcont hAbd J₀
  have hd' : ∀ t ∈ Ico (0 : ℝ) δ,
      HasDerivWithinAt (fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀)
        ((A t) (fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀ t)) (Ici t) t :=
    fun t ht => hasDerivWithinAt_Ici_of_Ici_zero (hd t ht) ht.1
  have hbd := forward_variational_gronwall_bound hM hcont hd' hAbd h0 t ht
  rw [mul_comm] at hbd
  exact hbd

noncomputable def fwdVariationalLinearMapAt
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1)
    (hAcont : ContinuousOn A (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) : E →L[ℝ] E := by
  let L : E →ₗ[ℝ] E :=
  { toFun := fun J₀ => fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀ t
    map_add' := fun J₁ J₂ => by
      have h := fwdVariationalSolutionFun_linear hδ hM hMδ hAcont hAbd 1 1 J₁ J₂ ht
      simpa using h
    map_smul' := fun c J => by
      have h := fwdVariationalSolutionFun_linear hδ hM hMδ hAcont hAbd c 0 J J ht
      have h_lhs : c • J + (0 : ℝ) • J = c • J := by simp
      have h_rhs : c • fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J t
            + (0 : ℝ) • fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J t
          = c • fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J t := by simp
      rw [h_lhs] at h; rw [h_rhs] at h; exact h }
  refine L.mkContinuous (exp (M * δ)) (fun J₀ => ?_)
  exact fwdVariationalSolutionFun_norm_le hδ hM hMδ hAcont hAbd J₀ ht

@[simp]
lemma fwdVariationalLinearMapAt_apply
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1)
    (hAcont : ContinuousOn A (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖A t‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) (J₀ : E) :
    fwdVariationalLinearMapAt hδ hM hMδ hAcont hAbd ht J₀
      = fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd J₀ t := rfl

end Operator

section Differentiation

theorem forward_flow_hasFDerivAt_initial
    {f : ℝ → E → E} {Φ : E → ℝ → E} {x₀ : E} {r : ℝ} {M δ : ℝ}
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (univ : Set (ℝ × E)))
    (hδ : 0 < δ) (hM : 0 ≤ M) (hMδ : M * δ < 1) (hr : 0 < r)
    (hΦ0 : ∀ x ∈ closedBall x₀ r, Φ x 0 = x)
    (hΦcont : ∀ x ∈ closedBall x₀ r, ContinuousOn (fun s : ℝ => Φ x s) (Icc (0 : ℝ) δ))
    (hΦderiv : ∀ x ∈ closedBall x₀ r, ∀ t ∈ Ico (0 : ℝ) δ,
      HasDerivWithinAt (fun s : ℝ => Φ x s) (f t (Φ x t)) (Ici t) t)
    (hΦlip : ∃ L' : ℝ≥0, ∀ t ∈ Icc (0 : ℝ) δ,
      LipschitzOnWith L' (fun x : E => Φ x t) (closedBall x₀ r))
    (hAcont : ContinuousOn (fun t => fderiv ℝ (f t) (Φ x₀ t)) (Icc (0 : ℝ) δ))
    (hAbd : ∀ t ∈ Icc (0 : ℝ) δ, ‖fderiv ℝ (f t) (Φ x₀ t)‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) δ) :
    HasFDerivAt (fun x => Φ x t)
      (fwdVariationalLinearMapAt (A := fun s => fderiv ℝ (f s) (Φ x₀ s))
        hδ hM hMδ hAcont hAbd ht) x₀ := by
  let W := fwdVariationalSolutionFun hδ hM hMδ hAcont hAbd
  refine Flow.hasFDerivAt_flow_of_variation (Φ := uncurry Φ) (vSolution := W)
    isOpen_univ hf_C1 hr (left_mem_Icc.mpr hδ.le) ht hΦ0 ?_ hΦlip
    (fun _ _ => mem_univ _) hAbd ?_ (fun _ => rfl)
  · intro x hx s hs
    have hvel : ContinuousOn (fun t => f t (Φ x t)) (Icc 0 δ) :=
      hf_C1.continuousOn.comp (continuousOn_id.prodMk (hΦcont x hx)) (mapsTo_univ _ _)
    exact (hΦcont x hx).hasDerivWithinAt_Icc_of_hasDeriv_right hvel
      (fun t ht => (hΦderiv x hx t (Ioo_subset_Ico_self ht)).mono Ioi_subset_Ici_self) hs
  · intro h
    obtain ⟨hi, hc, hd⟩ := fwdVariationalSolutionFun_spec hδ hM hMδ hAcont hAbd h
    refine ⟨hi, fun s hs => hc.hasDerivWithinAt_Icc_of_hasDeriv_right
      (hAcont.clm_apply hc) (fun t ht => ?_) hs⟩
    exact (hd t (Ioo_subset_Ico_self ht)).mono
      (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr ht.1.le))

end Differentiation

end DifferentialGeometry.Analysis.ODE
