/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.UnitBallApproximationCore.Dilation
import ReasLib.MeasureTheory.Function.LpSeminorm.Affine
import Mathlib.Analysis.Convex.Topology

/-!
# Smooth density on bounded convex open sets

Contract the closure into the domain, approximate on this compact subset,
and let the contraction tend to the identity. The construction works for
any centre satisfying the inward mapping condition, also at p = 1.
-/

noncomputable section

open MeasureTheory Metric Filter Topology
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

open Set

/-- Approximation in the strong Sobolev topology by global smooth functions
of compact support. A family of inward homotheties suffices. -/
theorem MemW1pWitness.exists_smooth_approx_of_inward_dilation
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp' : p ≠ ∞) {Ω : Set E}
    (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    {u : E → ℝ} (hw : MemW1pWitness p u Ω) (c : E)
    (hin : ∀ᶠ t : ℝ in 𝓝[<] 1, MapsTo (fun x => (1 - t) • c + t • x) (closure Ω) Ω) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧ TendstoInLp p (volume.restrict Ω) φ u ∧
      TendstoInLp p (volume.restrict Ω) (fun n => gradient (φ n)) hw.weakGrad := by
  let S (t : ℝ) (x : E) := (1 - t) • c + t • x
  let μ := volume.restrict Ω
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hb : Tendsto (fun t : ℝ => (1 - t) • c) (𝓝[<] 1) (𝓝 (0 : E)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).smul_const c
  have hm : ∀ᶠ t : ℝ in 𝓝[<] 1, MapsTo (S t) Ω Ω :=
    hin.mono fun _ h => h.mono_left subset_closure
  have hu := hw.memLp.tendsto_eLpNorm_comp_add_smul_sub_restrict
    hΩ.measurableSet hp.out hp' hb ht hm
  have hg := hw.weakGrad_memLp.tendsto_eLpNorm_smul_sub hp.out
    (hw.weakGrad_memLp.tendsto_eLpNorm_comp_add_smul_sub_restrict
      hΩ.measurableSet hp.out hp' hb ht hm) ht
  have happ (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
        eLpNorm (ψ - u) p μ ≤ ε + ε ∧ eLpNorm (gradient ψ - hw.weakGrad) p μ ≤ ε + ε := by
    obtain ⟨t, ht₀, hS, hv, hg'⟩ := ((ht.eventually_ne one_ne_zero).and
      (hin.and ((ENNReal.tendsto_nhds_zero.mp hu ε hε).and
        (ENNReal.tendsto_nhds_zero.mp hg ε hε)))).exists
    let w := hw.compAddSmul ((1 - t) • c) ht₀
    have hopen : IsOpen (S t ⁻¹' Ω) := hΩ.preimage (by unfold S; fun_prop)
    obtain ⟨φ, hs, hcomp, _, hv', hg''⟩ :=
      w.exists_smooth_approx_on_compact hp' hopen hc hS subset_closure
    obtain ⟨n, hn, hn'⟩ := ((ENNReal.tendsto_nhds_zero.mp hv'.tendsto_eLpNorm ε hε).and
      (ENNReal.tendsto_nhds_zero.mp hg''.tendsto_eLpNorm ε hε)).exists
    refine ⟨φ n, hs n, hcomp n, ?_, ?_⟩
    · rw [← sub_add_sub_cancel (φ n) (u ∘ S t) u]
      exact (eLpNorm_add_le hp.out).trans (add_le_add hn hv)
    · rw [← sub_add_sub_cancel (gradient (φ n)) w.weakGrad hw.weakGrad]
      exact (eLpNorm_add_le hp.out).trans (add_le_add hn' hg')
  let ε (n : ℕ) := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using!
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hε' : Tendsto (fun n => ε n + ε n) atTop (𝓝 0) := by simpa using hε.add hε
  choose φ hs hcomp hv hgrad using fun n => happ (ε n) (by unfold ε; positivity)
  refine ⟨φ, hs, hcomp, hw.tendstoInLp_of_approximation hs hcomp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε' (fun _ => zero_le) hv)
    (fun i => ?_)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε'
    (fun _ => zero_le) fun n => le_trans ?_ (hgrad n)
  simpa only [Pi.sub_apply, PiLp.sub_apply, gradient_apply_eq_fderiv_single] using!
    eLpNorm_eval_piLp_le (μ := μ) p (gradient (φ n) - hw.weakGrad) i

/-- Strong smooth density on bounded convex open sets. -/
theorem MemW1pWitness.exists_smooth_approx_of_convex
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ∞) {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hc : Convex ℝ Ω)
    {u : E → ℝ} (hw : MemW1pWitness p u Ω) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧ TendstoInLp p (volume.restrict Ω) φ u ∧
      TendstoInLp p (volume.restrict Ω) (fun n => gradient (φ n)) hw.weakGrad := by
  by_cases h : Ω.Nonempty
  · obtain ⟨c, hcx⟩ := h
    apply hw.exists_smooth_approx_of_inward_dilation hp' hΩ hb.isCompact_closure c
    filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1) :
      Ioi (0 : ℝ) ∈ 𝓝 1) |> mem_nhdsWithin_of_mem_nhds] with t ht ht' x hx
    exact interior_subset (hc.combo_interior_closure_mem_interior (hΩ.interior_eq.symm ▸ hcx)
      hx (sub_pos.mpr (show t < 1 from ht)) (le_of_lt ht') (sub_add_cancel 1 t))
  · apply hw.exists_smooth_approx_of_inward_dilation hp' hΩ hb.isCompact_closure 0
    simp [not_nonempty_iff_eq_empty.mp h]

/-- The unit-ball case with any finite exponent at least one. -/
theorem exists_smooth_W1p_approx_on_unitBall_of_one_le
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨φ, hs, hc, hv, hg⟩ := hw.exists_smooth_approx_of_convex ENNReal.ofReal_ne_top
    isOpen_ball isBounded_ball (convex_ball _ _)
  refine ⟨φ, hs, hc, hv.tendsto_eLpNorm, fun i => ?_⟩
  simpa only [gradient_apply_eq_fderiv_single, Pi.sub_apply] using! (hg.eval_piLp i).tendsto_eLpNorm

theorem exists_smooth_W1p_approx_on_unitBall
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by
  exact exists_smooth_W1p_approx_on_unitBall_of_one_le hp.le hw

theorem exists_smooth_W1p_oneShot_on_unitBall
    {p : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u (Metric.ball (0 : E) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧
      eLpNorm (fun x => ψ x - u x)
        (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε ∧
      ∀ i : Fin d,
        eLpNorm
          (fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          (ENNReal.ofReal p) (volume.restrict (Metric.ball (0 : E) 1)) < ENNReal.ofReal ε := by
  obtain ⟨φ, hs, hc, hv, hg⟩ := exists_smooth_W1p_approx_on_unitBall hp hw
  have hε' := ENNReal.ofReal_pos.mpr hε
  obtain ⟨n, hn, hn'⟩ := ((hv.eventually (gt_mem_nhds hε')).and
    (eventually_all.2 fun i => (hg i).eventually (gt_mem_nhds hε'))).exists
  exact ⟨φ n, hs n, hc n, hn, hn'⟩

theorem exists_smooth_W12_approx_on_unitBall
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          2 (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            2 (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by
  obtain ⟨φ, hs, hc, hv, hg⟩ := hw.exists_smooth_approx_of_convex (by simp)
    isOpen_ball isBounded_ball (convex_ball _ _)
  refine ⟨φ, hs, hc, hv.tendsto_eLpNorm, fun i => ?_⟩
  simpa only [gradient_apply_eq_fderiv_single, Pi.sub_apply] using! (hg.eval_piLp i).tendsto_eLpNorm

end DeGiorgi
