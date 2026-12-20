/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Normed.CompactFiber
import ReasLib.Analysis.Calculus.FDeriv.Prod
import ReasLib.Topology.Compactness.Parameter
import ReasLib.Analysis.ODE.Gronwall.Variation
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.C1Regularity.VariationalSolutionOperator
import Mathlib.Analysis.Calculus.MeanValue


noncomputable section

open Set Function Filter Metric Asymptotics Real
open scoped Topology NNReal Uniformity

namespace DifferentialGeometry
namespace Analysis
namespace ODE
namespace Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

section GronwallBoundEstimate

@[deprecated_arg hx _hx (since := "2026-12-15")]
theorem gronwallBound_zero_le {K ε x : ℝ} (hK : 0 < K) (hε : 0 ≤ ε) (_hx : 0 ≤ x) :
    gronwallBound 0 K ε x ≤ ε * x * exp (K * x) := by
  exact _root_.ODE.gronwallBound_zero_le_mul_exp hK.le hε x

end GronwallBoundEstimate

section ResidualEstimate

variable {f : ℝ → E → E}

omit [CompleteSpace E] in
lemma norm_residual_le_of_diffOn
    (t : ℝ) (x v : E) {S : Set E} (hS : Convex ℝ S)
    (hf_diff : ∀ z ∈ S, DifferentiableAt ℝ (f t) z)
    (hx : x ∈ S) (hxv : x + v ∈ S)
    {C : ℝ}
    (hC : ∀ z ∈ S, ‖fderiv ℝ (f t) z - fderiv ℝ (f t) x‖ ≤ C) :
    ‖f t (x + v) - f t x - (fderiv ℝ (f t) x) v‖ ≤ C * ‖v‖ := by
  simpa only [add_sub_cancel_left] using
    hS.norm_image_sub_le_of_norm_fderiv_le' hf_diff hC hx hxv

end ResidualEstimate

section UniformPartial

variable {f : ℝ → E → E}

omit [CompleteSpace E] in
/-- A common radius both stays in the open domain of the vector field
and controls the variation of its spatial derivative along a compact orbit. -/
theorem exists_uniform_partial_fderiv_on_graph
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 1 (uncurry f) Ω)
    {a b : ℝ} {α : ℝ → E} (hα : ContinuousOn α (Icc a b))
    (hg : ∀ s ∈ Icc a b, (s, α s) ∈ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ s ∈ Icc a b, ∀ z ∈ ball (α s) d, (s, z) ∈ Ω ∧
      ‖fderiv ℝ (f s) z - fderiv ℝ (f s) (α s)‖ < ε := by
  let K := (fun s => (s, α s)) '' Icc a b
  have hk : IsCompact K :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hα)
  have hsub : K ⊆ Ω := image_subset_iff.mpr fun s hs => hg s hs
  let D (p : ℝ × E) := fderiv ℝ (f p.1) p.2
  have hD : ContinuousOn D Ω :=
    (hf.fderiv_prodMk_right (k := 0) hΩ (by simp)).continuousOn
  have hu : ∀ᶠ v in 𝓝 (0 : E), ∀ p ∈ K, (p.1, p.2 + v) ∈ Ω :=
    hk.eventually_forall_mem (fun v p => (p.1, p.2 + v)) Ω
      (fun p hp => hΩ.mem_nhds (by simpa using hsub hp))
  let g (z : (ℝ × E) × E) := D (z.1.1, z.1.2 + z.2)
  have hc (p : ℝ × E) (hp : p ∈ K) : ContinuousAt g (p, 0) := by
    have hn : Ω ∈ 𝓝 (p.1, p.2 + 0) := hΩ.mem_nhds (by simpa using hsub hp)
    exact (hD.continuousAt hn).comp (x := (p, 0)) (f := fun z : (ℝ × E) × E =>
      (z.1.1, z.1.2 + z.2)) (by fun_prop)
  obtain ⟨d, hd, hb⟩ := Metric.eventually_nhds_iff.mp hu
  obtain ⟨r, hr, he⟩ := hk.exists_pos_forall_norm_sub_lt hc hε
  refine ⟨min d r, lt_min hd hr, fun s hs z hz => ?_⟩
  rw [mem_ball, dist_eq_norm, lt_min_iff] at hz
  have hp : (s, α s) ∈ K := ⟨s, hs, rfl⟩
  constructor
  · simpa using hb (by simpa using hz.1 : dist (z - α s) 0 < d) _ hp
  · simpa [g, D] using he _ hp _ hz.2

omit [CompleteSpace E] in
lemma exists_uniform_partial_fderiv_of_contDiffOn_univ
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {a b : ℝ} (α : ℝ → E) (hα : ContinuousOn α (Icc a b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ Icc a b, ∀ z : E, ‖z - α τ‖ < δ →
      ‖fderiv ℝ (f τ) z - fderiv ℝ (f τ) (α τ)‖ < ε := by
  obtain ⟨d, hd, hh⟩ := exists_uniform_partial_fderiv_on_graph isOpen_univ hf_C1 hα
    (fun _ _ => mem_univ _) hε
  exact ⟨d, hd, fun s hs z hz => (hh s hs z (by rwa [mem_ball, dist_eq_norm])).2⟩

end UniformPartial

section MainTheorem

variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}


omit [CompleteSpace E] in
/-- The solution of the variational equation differentiates the flow.
This argument works for an arbitrary time interval, also at its endpoints.
Only the reference orbit has to lie in the smooth domain. -/
theorem hasFDerivAt_flow_of_variation
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω) (hf_C1 : ContDiffOn ℝ 1 (uncurry f) Ω)
    {a b t M ρ : ℝ} (hr' : 0 < ρ) (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hi : ∀ x ∈ closedBall x₀ ρ, Φ (x, t₀) = x)
    (hder : ∀ x ∈ closedBall x₀ ρ, ∀ s ∈ Icc a b, HasDerivWithinAt
      (fun u => Φ (x, u)) (f s (Φ (x, s))) (Icc a b) s)
    (hLip : ∃ L : ℝ≥0, ∀ s ∈ Icc a b, LipschitzOnWith L
      (fun x => Φ (x, s)) (closedBall x₀ ρ))
    (hgraph : ∀ s ∈ Icc a b, (s, Φ (x₀, s)) ∈ Ω)
    (hA_bd : ∀ s ∈ Icc a b, ‖fderiv ℝ (f s) (Φ (x₀, s))‖ ≤ M)
    {vSolution : E → ℝ → E} (hy : ∀ h : E, IsVariationalSolutionOn f
      (fun s => Φ (x₀, s)) h t₀ (vSolution h) (Icc a b))
    {D : E →L[ℝ] E} (hlin : ∀ h, D h = vSolution h t) :
    HasFDerivAt (fun x => Φ (x, t)) D x₀ := by
  have hx₀_in_ball := mem_closedBall_self (x := x₀) hr'.le
  have horbit : ContinuousOn (fun s => Φ (x₀, s)) (Icc a b) :=
    fun s hs => (hder _ hx₀_in_ball s hs).continuousWithinAt
  let A (s : ℝ) := fderiv ℝ (f s) (Φ (x₀, s))
  obtain ⟨L, hlip⟩ := hLip
  let R (h : E) (s : ℝ) := Φ (x₀ + h, s) - Φ (x₀, s) - vSolution h s
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [hlin]
  change (fun h => R h t) =o[𝓝 0] fun h => h
  have hball : ∀ᶠ h : E in 𝓝 0, x₀ + h ∈ closedBall x₀ ρ :=
    (continuousAt_const.add continuousAt_id).eventually
      (eventually_mem_set.mpr (by simpa using closedBall_mem_nhds x₀ hr'))
  refine isLittleO_of_gronwall (R := R) ht₀ ht ?_ M ?_
  · rw [isLittleO_iff]
    intro ε hε
    filter_upwards [hball] with h hh
    rw [show R h t₀ = 0 by
      unfold R
      rw [hi _ hh, hi _ hx₀_in_ball, (hy h).1,
        add_sub_cancel_left, sub_self], norm_zero]
    exact mul_nonneg hε.le (norm_nonneg _)
  -- Expand at the original orbit. The Lipschitz estimate controls the
  -- displacement of the actual perturbed orbit uniformly in time.
  intro ε hε
  let η := ε / (L + 1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨d, hd, hosc⟩ :=
    exists_uniform_partial_fderiv_on_graph hΩ hf_C1 horbit hgraph hη
  have hnear : ∀ᶠ h : E in 𝓝 0, (L : ℝ) * ‖h‖ < d :=
    (continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds (by simpa using hd))
  filter_upwards [hball, hnear] with h hh hsmall
  intro s hs
  let x := Φ (x₀, s)
  let v := Φ (x₀ + h, s) - x
  have hv : ‖v‖ ≤ (L : ℝ) * ‖h‖ := by
    simpa [v, x, dist_eq_norm] using (hlip s hs).dist_le_mul _ hh _ hx₀_in_ball
  have he : ‖f s (Φ (x₀ + h, s)) - f s x - A s v‖ ≤ ε * ‖h‖ := by
    have hdif (z : E) (hz : z ∈ ball x d) : DifferentiableAt ℝ (f s) z :=
      ((hf_C1.contDiffAt (hΩ.mem_nhds (hosc s hs z hz).1)).differentiableAt
        one_ne_zero).comp z ((differentiableAt_const s).prodMk differentiableAt_id)
    have hv' : x + v ∈ ball x d := by simpa using hv.trans_lt hsmall
    have hres := norm_residual_le_of_diffOn (f := f) s x v (convex_ball x d)
      hdif (mem_ball_self hd) hv' (C := η)
      (fun z hz => (hosc s hs z hz).2.le)
    rw [show x + v = Φ (x₀ + h, s) by unfold v; abel] at hres
    refine hres.trans ((mul_le_mul_of_nonneg_left hv hη.le).trans ?_)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq
      (div_mul_cancel₀ ε (by positivity))
  let e := f s (Φ (x₀ + h, s)) - f s x - A s v
  refine ⟨A s (R h s) + e, ?_, (norm_add_le _ _).trans
    (add_le_add ((A s).le_of_opNorm_le (hA_bd s hs) _) he)⟩
  have ha := hder _ hh s hs
  have hb := hder _ hx₀_in_ball s hs
  apply ((ha.sub hb).sub ((hy h).2 s hs)).congr_deriv
  simp only [R, e, v, x, A, map_sub]
  abel

theorem hasFDerivAt_flow_at_initial_of_isLocalFlow
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_C1 : ContDiffOn ℝ 1 (uncurry f) (Set.univ : Set (ℝ × E)))
    {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) (hMT : M * T < 1)
    (hsub : Icc (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax)
    (hA_bd : ∀ τ ∈ Icc (t₀ - T) (t₀ + T), ‖fderiv ℝ (f τ) (Φ ⟨x₀, τ⟩)‖ ≤ M)
    (hr : 0 < r)
    {t : ℝ} (ht : t ∈ Icc (t₀ - T) (t₀ + T)) :
    HasFDerivAt (fun x => Φ ⟨x, t⟩)
      (variationalLinearMapAt (f := f) (α := fun s => Φ ⟨x₀, s⟩) (t₀ := t₀)
        hT hM hMT
        ((hΦ.continuousOn_fderiv_along_orbit hf_C1 x₀
          (Metric.mem_closedBall_self (le_of_lt (by exact_mod_cast hr)))).mono hsub)
        hA_bd ht) x₀ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hx₀_in_ball : x₀ ∈ closedBall x₀ r := Metric.mem_closedBall_self (le_of_lt hr')
  set hA_cont :=
    (hΦ.continuousOn_fderiv_along_orbit hf_C1 x₀ hx₀_in_ball).mono hsub with hA_cont_def
  obtain ⟨L, hL⟩ := hΦ.exists_lipschitz
  exact hasFDerivAt_flow_of_variation (Φ := Φ) isOpen_univ hf_C1 hr'
    ⟨sub_le_self _ hT.le, le_add_of_nonneg_right hT.le⟩ ht hΦ.apply_initial
    (fun x hx s hs => (hΦ.hasDerivWithinAt x hx s (hsub hs)).mono hsub)
    ⟨L, fun s hs => hL s (hsub hs)⟩ (fun _ _ => mem_univ _) hA_bd
    (variationalSolutionFun_isSolution hT hM hMT hA_cont hA_bd) (fun _ => rfl)

end MainTheorem

end Flow
end ODE
end Analysis
end DifferentialGeometry

end
