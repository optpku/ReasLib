/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.Regularity
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.C1Regularity.JointFrechetDerivative


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

namespace IsLocalFlow

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma restrict_center
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x₁ : E} {r' : ℝ≥0}
    (hsub : closedBall x₁ (r' : ℝ) ⊆ closedBall x₀ (r : ℝ)) :
    IsLocalFlow f t₀ x₁ r' tmin tmax Φ where
  minTime_le_initial := hΦ.minTime_le_initial
  initial_le_maxTime := hΦ.initial_le_maxTime
  apply_initial := fun x hx => hΦ.apply_initial x (hsub hx)
  hasDerivWithinAt := fun x hx t ht => hΦ.hasDerivWithinAt x (hsub hx) t ht
  continuousOn := hΦ.continuousOn.mono (fun p hp => ⟨hsub hp.1, hp.2⟩)
  exists_lipschitz := by
    obtain ⟨L, hL⟩ := hΦ.exists_lipschitz
    exact ⟨L, fun t ht => (hL t ht).mono hsub⟩

omit [CompleteSpace E] in
lemma restrict_center_of_norm_le
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {x₁ : E} {r' : ℝ≥0}
    (hd : dist x₁ x₀ + (r' : ℝ) ≤ (r : ℝ)) :
    IsLocalFlow f t₀ x₁ r' tmin tmax Φ := by
  apply hΦ.restrict_center
  intro y hy
  rw [mem_closedBall] at hy ⊢
  have := dist_triangle y x₁ x₀
  linarith

end IsLocalFlow

section JointPointwise

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

theorem hasFDerivAt_flow_jointly_at
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (hρρ' : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M)
    {x : E} (hx : x ∈ closedBall x₀ (ρ : ℝ))
    {t : ℝ} (ht : t ∈ Ioo (t₀ - T) (t₀ + T)) :
    HasFDerivAt Φ
      (((variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x, s⟩) (t₀ := t₀)
            hT hM hMT
            (((((hΦ.restrict_center_of_norm_le
                (x₁ := x) (r' := r') (by
                  rw [mem_closedBall] at hx
                  linarith))).continuousOn_fderiv_along_orbit hf_C1 x
              (Metric.mem_closedBall_self (by exact_mod_cast (le_of_lt hr'))))).mono hsub)
            (fun τ hτ => hA_bd x hx τ hτ) (Ioo_subset_Icc_self ht))).coprod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (f t (Φ ⟨x, t⟩))))
      (x, t) := by
  have hΦ' := hΦ.restrict_center_of_norm_le (x₁ := x) (r' := r') (by
    rw [mem_closedBall] at hx
    have hx_le : dist x x₀ ≤ (ρ : ℝ) := hx
    linarith)
  exact hasFDerivAt_flow_jointly_of_isLocalFlow hΦ' hf_C1 hT hM hMT hsub
    (fun τ hτ => hA_bd x hx τ hτ) hr' ht

end JointPointwise

section GronwallCompare

variable {f : ℝ → E → E} {t₀ : ℝ}

omit [CompleteSpace E] in
theorem variationalSolution_compare_norm
    {α₁ α₂ : ℝ → E} {T M ε : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hA₂_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (hA₁_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (hA_diff : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {δ : E} {y₁ y₂ : ℝ → E}
    (h₁ : IsVariationalSolutionOn f α₁ δ t₀ y₁ (Icc (t₀ - T) (t₀ + T)))
    (h₂ : IsVariationalSolutionOn f α₂ δ t₀ y₂ (Icc (t₀ - T) (t₀ + T))) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      ‖y₁ t - y₂ t‖ ≤ ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := by
  intro t ht
  let A₁ := fun s => fderiv ℝ (f s) (α₁ s)
  let A₂ := fun s => fderiv ℝ (f s) (α₂ s)
  let w := fun s => y₁ s - y₂ s
  let η := ε * (‖δ‖ * exp (M * T))
  have hη : 0 ≤ η := mul_nonneg hε (by positivity)
  have hc : t₀ ∈ Icc (t₀ - T) (t₀ + T) := ⟨sub_le_self _ hT.le, le_add_of_nonneg_right hT.le⟩
  have htime : |t - t₀| ≤ T := abs_le.mpr (by constructor <;> linarith [ht.1, ht.2])
  have hd (s) (hs : s ∈ Icc (t₀ - T) (t₀ + T)) :
      HasDerivWithinAt w (A₁ s (y₁ s) - A₂ s (y₂ s)) (Icc (t₀ - T) (t₀ + T)) s :=
    (h₁.2 s hs).sub (h₂.2 s hs)
  have hi : ‖w t₀‖ ≤ 0 := by simp [w, h₁.1, h₂.1]
  have hy := IsVariationalSolutionOn.norm_le_exp_of_mem_Icc hT.le hM h₁ hA₁_bd
  have hb (s) (hs : s ∈ Icc (t₀ - T) (t₀ + T)) :
      ‖A₁ s (y₁ s) - A₂ s (y₂ s)‖ ≤ M * ‖w s‖ + η := by
    rw [show A₁ s (y₁ s) - A₂ s (y₂ s) = A₂ s (w s) + (A₁ s - A₂ s) (y₁ s) by
      simp only [w, map_sub, sub_apply]; abel]
    exact (norm_add_le _ _).trans (add_le_add ((A₂ s).le_of_opNorm_le (hA₂_bd s hs) _)
      (((A₁ s - A₂ s).le_of_opNorm_le (hA_diff s hs) _).trans
        (mul_le_mul_of_nonneg_left (hy s hs) hε)))
  refine (norm_le_gronwallBound_of_hasDerivWithinAt hc ht hd hi hb).trans
    ((gronwallBound_mono le_rfl hη hM htime).trans
      ((_root_.ODE.gronwallBound_zero_le_mul_exp hM hη T).trans_eq ?_))
  simp only [η, mul_assoc]

omit [CompleteSpace E] in
theorem opNorm_sub_le_of_var
    {α₁ α₂ : ℝ → E} {T M ε : ℝ}
    (hT : 0 < T) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hA₂_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (hA₁_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (hA_diff : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {Y₁ Y₂ : ℝ → E →L[ℝ] E}
    (h₁ : ∀ δ, IsVariationalSolutionOn f α₁ δ t₀ (fun s => Y₁ s δ)
      (Icc (t₀ - T) (t₀ + T)))
    (h₂ : ∀ δ, IsVariationalSolutionOn f α₂ δ t₀ (fun s => Y₂ s δ)
      (Icc (t₀ - T) (t₀ + T))) :
    ∀ t ∈ Icc (t₀ - T) (t₀ + T),
      ‖Y₁ t - Y₂ t‖ ≤ ε * exp (M * T) * T * exp (M * T) := by
  intro t ht
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hε (le_of_lt (exp_pos _))) hT.le)
      (le_of_lt (exp_pos _)))
  intro δ
  rw [sub_apply]
  have hcompare := variationalSolution_compare_norm hT hM hε
    hA₂_bd hA₁_bd hA_diff (h₁ δ) (h₂ δ) t ht
  calc
    ‖Y₁ t δ - Y₂ t δ‖ ≤
        ε * ‖δ‖ * exp (M * T) * T * exp (M * T) := hcompare
    _ = (ε * exp (M * T) * T * exp (M * T)) * ‖δ‖ := by ring

end GronwallCompare

section VariationalCLMContinuity

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

lemma variationalLinearMapAt_opNorm_sub_bound
    {α₁ α₂ : ℝ → E} {T M ε : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1) (hε : 0 ≤ ε)
    (hA₁_cont : ContinuousOn (fun τ => fderiv ℝ (f τ) (α₁ τ)) (Icc (t₀ - T) (t₀ + T)))
    (hA₂_cont : ContinuousOn (fun τ => fderiv ℝ (f τ) (α₂ τ)) (Icc (t₀ - T) (t₀ + T)))
    (hA₁_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₁ τ)‖ ≤ M)
    (hA₂_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α₂ τ)‖ ≤ M)
    (hA_diff : ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (α₁ τ) - fderiv ℝ (f τ) (α₂ τ)‖ ≤ ε)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖variationalLinearMapAt (f := f) (α := α₁) (t₀ := t₀) hT hM hMT hA₁_cont hA₁_bd ht
      - variationalLinearMapAt (f := f) (α := α₂) (t₀ := t₀) hT hM hMT hA₂_cont hA₂_bd ht‖
      ≤ ε * exp (M * T) * T * exp (M * T) := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (mul_nonneg hε (le_of_lt (exp_pos _))) (le_of_lt hT))
      (le_of_lt (exp_pos _)))
  intro δ
  set L₁ := variationalLinearMapAt (f := f) (α := α₁) (t₀ := t₀) hT hM hMT hA₁_cont hA₁_bd ht
  set L₂ := variationalLinearMapAt (f := f) (α := α₂) (t₀ := t₀) hT hM hMT hA₂_cont hA₂_bd ht
  set y₁ : ℝ → E := variationalSolutionFun (f := f) (α := α₁) hT hM hMT hA₁_cont hA₁_bd δ
  set y₂ : ℝ → E := variationalSolutionFun (f := f) (α := α₂) hT hM hMT hA₂_cont hA₂_bd δ
  have hL₁_eq : L₁ δ = y₁ t :=
    variationalLinearMapAt_apply hT hM hMT hA₁_cont hA₁_bd ht δ
  have hL₂_eq : L₂ δ = y₂ t :=
    variationalLinearMapAt_apply hT hM hMT hA₂_cont hA₂_bd ht δ
  have h_sub : (L₁ - L₂) δ = y₁ t - y₂ t := by
    rw [sub_apply, hL₁_eq, hL₂_eq]
  rw [h_sub]
  have h₁ := variationalSolutionFun_isSolution hT hM hMT hA₁_cont hA₁_bd δ
  have h₂ := variationalSolutionFun_isSolution hT hM hMT hA₂_cont hA₂_bd δ
  have hcompare := variationalSolution_compare_norm hT hM hε
    hA₂_bd hA₁_bd hA_diff h₁ h₂ t ht
  have hgoal :
      ε * ‖δ‖ * exp (M * T) * T * exp (M * T)
        = ε * exp (M * T) * T * exp (M * T) * ‖δ‖ := by ring
  linarith [hcompare, hgoal]

lemma variationalLinearMapAt_opNorm_time_lipschitz
    {α : ℝ → E} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hA_cont : ContinuousOn (fun τ => fderiv ℝ (f τ) (α τ)) (Icc (t₀ - T) (t₀ + T)))
    (hA_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (α τ)‖ ≤ M)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (t₀ - T) (t₀ + T)) (ht₂ : t₂ ∈ Icc (t₀ - T) (t₀ + T)) :
    ‖variationalLinearMapAt (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd ht₁
      - variationalLinearMapAt (f := f) (α := α) (t₀ := t₀) hT hM hMT hA_cont hA_bd ht₂‖
      ≤ M * exp (M * T) * |t₁ - t₂| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro δ
  let y := variationalSolutionFun (f := f) (α := α) hT hM hMT hA_cont hA_bd δ
  have hy := variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd δ
  have hb (s) (hs : s ∈ Icc (t₀ - T) (t₀ + T)) :
      ‖fderiv ℝ (f s) (α s) (y s)‖ ≤ M * (‖δ‖ * exp (M * T)) :=
    ((fderiv ℝ (f s) (α s)).le_of_opNorm_le (hA_bd s hs) _).trans
      (mul_le_mul_of_nonneg_left (IsVariationalSolutionOn.norm_le_exp_of_mem_Icc hT.le hM hy hA_bd s hs) hM)
  rw [sub_apply, variationalLinearMapAt_apply, variationalLinearMapAt_apply]
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hy.2 hb ht₂ ht₁).trans_eq ?_
  rw [Real.norm_eq_abs]
  ring

end VariationalCLMContinuity

section JointContinuity

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

omit [CompleteSpace E] in
lemma continuousOn_fderiv_jointly
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T : ℝ}
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ : ℝ} (hρ_le : ρ ≤ (r : ℝ)) :
    ContinuousOn (fun p : E × ℝ => fderiv ℝ (f p.2) (Φ ⟨p.1, p.2⟩))
      (closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)) := by
  exact hΦ.continuousOn_spatialCoeff (Set.prod_mono (closedBall_subset_closedBall hρ_le) hsub)
    isOpen_univ hf_C1 (fun _ _ => mem_univ _)

end JointContinuity

section ContDiffOnUpgrade

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

lemma differentiableOn_flow_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ r' : ℝ≥0} (hr' : 0 < r')
    (hρρ' : (ρ : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ : ℝ), ∀ τ ∈ Icc (t₀ - T) (t₀ + T),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    DifferentiableOn ℝ Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  intro p hp
  rcases hp with ⟨hp_x, hp_t⟩
  rw [mem_ball] at hp_x
  obtain ⟨x, t⟩ := p
  have hx_cb : x ∈ closedBall x₀ (ρ : ℝ) := mem_closedBall.mpr (le_of_lt hp_x)
  have h := hasFDerivAt_flow_jointly_at hΦ hf_C1 hT hM hMT hsub hr' hρρ' hA_bd hx_cb hp_t
  exact h.differentiableAt.differentiableWithinAt

omit [CompleteSpace E] in
lemma continuousOn_timePiece
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T : ℝ}
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ : ℝ} (hρ_le : ρ ≤ (r : ℝ)) :
    ContinuousOn (fun q : E × ℝ => f q.2 (Φ ⟨q.1, q.2⟩))
      (closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)) := by
  set K : Set (E × ℝ) := closedBall x₀ ρ ×ˢ Icc (t₀ - T) (t₀ + T)
  have hK_sub : K ⊆ closedBall x₀ r ×ˢ Icc tmin tmax := fun p hp =>
    ⟨closedBall_subset_closedBall hρ_le hp.1, hsub hp.2⟩
  have hΦ_cont : ContinuousOn Φ K := hΦ.continuousOn.mono hK_sub
  have hmap : ContinuousOn (fun q : E × ℝ => ((q.2, Φ ⟨q.1, q.2⟩) : ℝ × E)) K :=
    ContinuousOn.prodMk continuousOn_snd hΦ_cont
  have hf_cont : Continuous (uncurry f) :=
    continuousOn_univ.mp hf_C1.continuousOn
  have hmt : MapsTo (fun q : E × ℝ => ((q.2, Φ ⟨q.1, q.2⟩) : ℝ × E)) K
      (Set.univ : Set (ℝ × E)) := fun _ _ => mem_univ _
  exact hf_cont.continuousOn.comp hmap hmt

omit [CompleteSpace E] in
lemma uniformly_close_fderiv_in_x
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T T' : ℝ} (hT'_lt : T' < T)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    {ρ ρ' : ℝ} (hρ_le : ρ ≤ (r : ℝ)) (hρ'_lt : ρ' < ρ)
    {x : E} (hx : dist x x₀ < ρ')
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ xq : E, dist xq x < δ →
      ∀ τ ∈ Icc (t₀ - T') (t₀ + T'),
        ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩) - fderiv ℝ (f τ) (Φ ⟨xq, τ⟩)‖ < ε := by
  let A := fun p : E × ℝ => fderiv ℝ (f p.2) (Φ p)
  have hc := continuousOn_fderiv_jointly hΦ hf_C1 hsub hρ_le
  have ha (s) (hs : s ∈ Icc (t₀ - T') (t₀ + T')) : ContinuousAt A (x, s) :=
    hc.continuousAt (prod_mem_nhds
      (closedBall_mem_nhds_of_mem (mem_ball.mpr (hx.trans hρ'_lt)))
      (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp
    (isCompact_Icc.eventually_forall_dist_lt ha hε)
  refine ⟨δ, hδ, fun z hz s hs => ?_⟩
  rw [← dist_eq_norm]
  exact hb hz s hs

@[deprecated_arg hM _hM (since := "2026-12-15"),
  deprecated_arg hMT_mid _hMT_mid (since := "2026-12-15"),
  deprecated_arg hr' _hr' (since := "2026-12-15"),
  deprecated_arg hρρ' _hρρ' (since := "2026-12-15"),
  deprecated_arg hA_bd _hA_bd (since := "2026-12-15")]
theorem continuousOn_fderiv_flow_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (_hM : 0 ≤ M) (_hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (_hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (_hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (_hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContinuousOn (fderiv ℝ Φ)
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hr : ball x₀ (ρ : ℝ) ⊆ closedBall x₀ (r : ℝ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      ((hρ_lt_mid.trans hρ_mid_lt_out).le.trans hρ_out_le_r))
  have hi : Ioo (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax :=
    Ioo_subset_Icc_self.trans ((Icc_subset_Icc (by linarith) (by linarith)).trans hsub)
  have hc := hΦ.contDiffOn_nat_of_mapsTo isOpen_ball hr
    (show t₀ ∈ Ioo (t₀ - T) (t₀ + T) from ⟨by linarith, by linarith⟩)
    hi isOpen_univ 1 (by simpa using hf_C1) (fun _ _ => mem_univ _)
  exact hc.continuousOn_fderiv_of_isOpen (isOpen_ball.prod isOpen_Ioo) (by simp)

theorem contDiffOn_flow_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid) (hT_mid_lt_out : T_mid < T_out)
    (hM : 0 ≤ M) (hMT_mid : M * T_mid < 1)
    (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
    (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ)) (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
    (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
    (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ), ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContDiffOn ℝ 1 Φ ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hT_mid_pos : 0 < T_mid := lt_trans hT hT_lt_mid
  have hsub_mid_out : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc (t₀ - T_out) (t₀ + T_out) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hsub_mid : Icc (t₀ - T_mid) (t₀ + T_mid) ⊆ Icc tmin tmax := hsub_mid_out.trans hsub
  have hA_bd_mid : ∀ x ∈ closedBall x₀ (ρ_mid : ℝ), ∀ τ ∈ Icc (t₀ - T_mid) (t₀ + T_mid),
      ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M := fun x hx τ hτ =>
    hA_bd x (closedBall_subset_closedBall (le_of_lt hρ_mid_lt_out) hx) τ (hsub_mid_out hτ)
  set U : Set (E × ℝ) := (ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  rw [show (1 : WithTop ℕ∞) = (0 + 1 : WithTop ℕ∞) by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hU_open]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rcases hp with ⟨hp_x, hp_t⟩
    rw [mem_ball] at hp_x
    obtain ⟨x, t⟩ := p
    have hx_cb_mid : x ∈ closedBall x₀ (ρ_mid : ℝ) :=
      mem_closedBall.mpr (le_of_lt (lt_trans hp_x hρ_lt_mid))
    have hp_t_mid : t ∈ Ioo (t₀ - T_mid) (t₀ + T_mid) :=
      ⟨by linarith [hp_t.1], by linarith [hp_t.2]⟩
    have h := hasFDerivAt_flow_jointly_at hΦ hf_C1 hT_mid_pos hM hMT_mid hsub_mid hr' hρρ'
      hA_bd_mid hx_cb_mid hp_t_mid
    exact h.differentiableAt.differentiableWithinAt
  · intro h; exact absurd h (by decide)
  · rw [contDiffOn_zero]
    exact continuousOn_fderiv_flow_of_isLocalFlow hΦ hf_C1 hT hT_lt_mid hT_mid_lt_out hM
      hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd

end ContDiffOnUpgrade

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
