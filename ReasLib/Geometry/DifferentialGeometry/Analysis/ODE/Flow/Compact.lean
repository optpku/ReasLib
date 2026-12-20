/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Calculus.Deriv.LinearMap
import ReasLib.Analysis.ODE.Gronwall.Interval
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.Regularity
import ReasLib.Topology.Compactness.Positivity

/-!
# A common existence time for smooth flows on compact sets

The domain of the vector field is open. The time coordinate can be adjoined
as a state variable, which gives the same uniform result for time-dependent
systems without extending a vector field outside its domain.
-/

noncomputable section

namespace DifferentialGeometry.Analysis.ODE.Flow

open Set Function Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Smooth local flows in an open domain with a common time radius on K. -/
theorem exists_flow_on
    {Ω : Set E} (hΩ : IsOpen Ω)
    {v : E → E} (hv : ContDiffOn ℝ ∞ v Ω)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K,
      ∃ (U : Set E), IsOpen U ∧ y ∈ U ∧
        ∃ Ψ : E × ℝ → E,
          (∀ z ∈ U, Ψ (z, 0) = z) ∧
          ContDiffOn ℝ ∞ Ψ (U ×ˢ Ioo (-ε) ε) ∧
          (∀ z ∈ U, ∀ t ∈ Ioo (-ε) ε,
            HasDerivAt (fun s ↦ Ψ (z, s)) (v (Ψ (z, t))) t) ∧
          MapsTo Ψ (U ×ˢ Ioo (-ε) ε) Ω := by
  apply hK.exists_pos_forall_of_eventually
  intro y hy
  have hV : ContDiffOn ℝ ∞ (uncurry (fun _ : ℝ => v)) (Prod.snd ⁻¹' Ω) :=
    hv.comp contDiffOn_snd (fun _ h => h)
  have hOpen : IsOpen ((Prod.snd : ℝ × E → E) ⁻¹' Ω) := hΩ.preimage continuous_snd
  have h₁ : ContDiffAt ℝ 1 (uncurry (fun _ : ℝ => v)) (0, y) :=
    (hV.contDiffAt (hOpen.mem_nhds (hKΩ hy))).of_le (by simp)
  obtain ⟨r, T, hr, hT, Φ, hΦ⟩ := exists_isLocalFlow_of_contDiffAt _ h₁
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have ht : Icc (0 - T) (0 + T) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hn := prod_mem_nhds (closedBall_mem_nhds y hr') ht
  have hpre : Φ ⁻¹' Ω ∈ 𝓝 (y, (0 : ℝ)) :=
    (hΦ.continuousOn.continuousAt hn).preimage_mem_nhds (hΩ.mem_nhds (by
      rw [hΦ.apply_initial _ (mem_closedBall_self hr'.le)]
      exact hKΩ hy))
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hpre)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [ball_mem_nhds y hδ] with x hx
  rintro ε ⟨hε, hεδ⟩
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
  have hbox : ball y δ ×ˢ Ioo (-ε) ε ⊆
      (closedBall y r ×ˢ Icc (0 - T) (0 + T)) ∩ Φ ⁻¹' Ω := by
    rintro ⟨z,s⟩ ⟨hz, hs⟩
    apply hd
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (mem_ball.mp hz) (by simpa using (abs_lt.mpr hs).trans_le hεδ)
  have hu : ball y δ ⊆ closedBall y r := fun z hz => (hbox (a := (z,0)) ⟨hz,hzero⟩).1.1
  have hi : Ioo (-ε) ε ⊆ Icc (0 - T) (0 + T) :=
    fun s hs => (hbox (a := (x,s)) ⟨hx,hs⟩).1.2
  have hm : MapsTo Φ (ball y δ ×ˢ Ioo (-ε) ε) Ω := fun _ h => (hbox h).2
  exact ⟨ball y δ, isOpen_ball, hx, Φ, fun z hz => hΦ.apply_initial z (hu hz),
    hΦ.contDiffOn_infty_of_mapsTo isOpen_ball hu hzero hi hOpen hV hm,
    fun z hz s hs => (hΦ.hasDerivWithinAt z (hu hz) s (hi hs)).hasDerivAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) hi), hm⟩

theorem exists_uniform_flow
    {v : E → E} (hv : ContDiff ℝ ∞ v) {K : Set E} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K,
      ∃ (U : Set E), IsOpen U ∧ y ∈ U ∧
        ∃ Ψ : E × ℝ → E,
          (∀ z ∈ U, Ψ (z, 0) = z) ∧
          ContDiffOn ℝ ∞ Ψ (U ×ˢ Ioo (-ε) ε) ∧
          ∀ z ∈ U, ∀ t ∈ Ioo (-ε) ε,
            HasDerivAt (fun s ↦ Ψ (z, s)) (v (Ψ (z, t))) t := by
  obtain ⟨ε, hε, h⟩ := exists_flow_on isOpen_univ hv.contDiffOn hK (subset_univ _)
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨U, hU, hyU, Φ, hi, hc, hd, _⟩ := h y hy
  exact ⟨U, hU, hyU, Φ, hi, hc, hd⟩

/-- A time-dependent system with initial time and state ranging over a
compact subset of its open domain. Adjoining the clock lets us use one
time radius even when the initial times differ. -/
theorem exists_time_dependent_flow_on
    {Ω : Set (ℝ × E)} (hΩ : IsOpen Ω)
    {f : ℝ → E → E} (hf : ContDiffOn ℝ ∞ (uncurry f) Ω)
    {K : Set (ℝ × E)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K,
      ∃ U : Set E, IsOpen U ∧ p.2 ∈ U ∧
        ∃ Φ : E × ℝ → E,
          (∀ z ∈ U, Φ (z, p.1) = z) ∧
          ContDiffOn ℝ ∞ Φ (U ×ˢ Ioo (p.1 - ε) (p.1 + ε)) ∧
          (∀ z ∈ U, ∀ s ∈ Ioo (p.1 - ε) (p.1 + ε),
            HasDerivAt (fun r => Φ (z, r)) (f s (Φ (z, s))) s) ∧
          MapsTo (fun q => (q.2, Φ q)) (U ×ˢ Ioo (p.1 - ε) (p.1 + ε)) Ω := by
  let v : ℝ × E → ℝ × E := fun q => (1, f q.1 q.2)
  obtain ⟨ε, hε, hlocal⟩ :=
    exists_flow_on hΩ (v := v) (contDiffOn_const.prodMk hf) hK hKΩ
  refine ⟨ε, hε, fun p hp => ?_⟩
  obtain ⟨W, hW, hpW, Ψ, hi, hc, hd, hm⟩ := hlocal p hp
  let U := (fun z : E => (p.1, z)) ⁻¹' W
  let lift : E × ℝ → (ℝ × E) × ℝ := fun q => ((p.1, q.1), q.2 - p.1)
  have hsub : MapsTo lift (U ×ˢ Ioo (p.1 - ε) (p.1 + ε)) (W ×ˢ Ioo (-ε) ε) := by
    rintro ⟨z, s⟩ ⟨hz, hs⟩
    change s ∈ Ioo (p.1 - ε) (p.1 + ε) at hs
    exact ⟨hz, show s - p.1 ∈ Ioo (-ε) ε from ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  have htime (z : E) (hz : z ∈ U) (s : ℝ) (hs : s ∈ Ioo (p.1 - ε) (p.1 + ε)) :
      (Ψ (lift (z, s))).1 = s := by
    have h := ordConnected_Ioo.eq_add_sub_of_hasDerivWithinAt_one
      (φ := fun t => (Ψ ((p.1, z), t)).1)
      (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε, hε⟩)
      (fun t ht => ((hd (p.1, z) hz t ht).map_clm
        (ContinuousLinearMap.fst ℝ ℝ E)).hasDerivWithinAt)
      (@hsub (z, s) ⟨hz, hs⟩).2
    simpa only [lift, hi (p.1, z) hz, sub_zero, add_sub_cancel] using h
  refine ⟨U, hW.preimage (continuous_const.prodMk continuous_id), hpW,
    fun q => (Ψ (lift q)).2, ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [lift, sub_self, hi (p.1, z) hz]
  · exact (hc.comp ((contDiffOn_const.prodMk contDiffOn_fst).prodMk
      (contDiffOn_snd.sub contDiffOn_const)) hsub).snd
  · intro z hz s hs
    have h := ((hd (p.1, z) hz (s - p.1) (@hsub (z, s) ⟨hz, hs⟩).2).map_clm
      (ContinuousLinearMap.snd ℝ ℝ E)).comp_sub_const s p.1
    change HasDerivAt (fun t => (Ψ (lift (z, t))).2)
      (f (Ψ (lift (z, s))).1 (Ψ (lift (z, s))).2) s at h
    rw [htime z hz s hs] at h
    exact h
  · rintro ⟨z, s⟩ hzs
    have h := hm (hsub hzs)
    change ((Ψ (lift (z, s))).1, (Ψ (lift (z, s))).2) ∈ Ω at h
    rw [htime z hzs.1 s hzs.2] at h
    exact h

end DifferentialGeometry.Analysis.ODE.Flow
