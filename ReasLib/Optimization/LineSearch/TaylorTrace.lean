/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Optimization.LineSearch.Taylor
public import ReasLib.Analysis.Calculus.Gradient.Hessian
import ReasLib.Analysis.Calculus.LineMap

/-!
# Hessian sign from shrinking comparison steps

At a stationary point of a twice continuously differentiable objective, consider
positive step lengths tending to zero and directions tending to a limit. If every
trial value is at most the value at the base point, Taylor expansion implies that
the Hessian quadratic form in the limiting direction is nonpositive.
-/

public section

open Filter InnerProductSpace
open scoped Gradient Topology

namespace LineSearch

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- At a stationary point, upper comparisons along shrinking steps force the limiting
direction to have nonpositive Hessian quadratic form. -/
theorem hessian_nonpos_of_upper_trace (L : V → ℝ) (xE dE : V)
    (dEk : ℕ → V) (delta : ℕ → ℝ) (hC2Base : ContDiffAt ℝ 2 L xE)
    (hstationary : ∇ L xE = 0) (h_delta_pos : ∀ k, 0 < delta k)
    (hdEk : Tendsto dEk atTop (nhds dE)) (hdelta : Tendsto delta atTop (nhds (0 : ℝ)))
    (h_upper : ∀ k, L (xE + delta k • dEk k) ≤ L xE) :
    inner ℝ dE (hessian L xE dE) ≤ 0 := by
  let step : ℕ → V := fun k ↦ delta k • dEk k
  have hstep : Tendsto step atTop (nhds (0 : V)) := by
    simpa [step] using hdelta.smul hdEk
  obtain ⟨s, hs, hC2⟩ := hC2Base.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  have hBallC2 := hC2.mono hball
  have hSegmentEventually :
      ∀ᶠ k in atTop, segment ℝ xE (xE + step k) ⊆ Metric.ball xE r := by
    have hlim : Tendsto (fun k ↦ xE + step k) atTop (nhds xE) := by
      simpa using hstep.const_add xE
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds xE hr)] with k hk
    exact (convex_ball xE r).segment_subset (Metric.mem_ball_self hr) hk
  have hTaylorEventually :
      ∀ᶠ k in atTop,
        ∃ ξ : ℝ, ξ ∈ Set.uIoo (0 : ℝ) 1 ∧
          L (xE + step k) =
            L xE +
              (delta k ^ (2 : ℕ) / 2) *
                ((iteratedFDeriv ℝ 2 L (xE + ξ • step k)) ![dEk k, dEk k]) := by
    filter_upwards [hSegmentEventually] with k hsegment
    let φ : ℝ → ℝ := LineSearch.profile L xE (delta k • dEk k)
    have hφC2 : ContDiffOn ℝ 2 φ (Set.uIcc (0 : ℝ) 1) := by
      simpa [φ, step] using
        contDiffOn_scaledProfile L xE (dEk k) (delta k) hsegment hBallC2
    obtain ⟨ξ, hξ, hTaylor⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv
        (f := φ) (x := 1) (x₀ := 0) (n := 1) zero_ne_one hφC2
    have hξu : ξ ∈ Set.uIcc (0 : ℝ) 1 := ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩
    have hfirst :
        iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 =
          delta k * inner ℝ (∇ L xE) (dEk k) := by
      simpa [φ, step] using
        iteratedDerivWithin_one_scaledProfile_zero L xE (dEk k) (delta k)
          (Metric.isOpen_ball) hsegment hBallC2
    have hfirstZero :
        iteratedDerivWithin 1 φ (Set.uIcc (0 : ℝ) 1) 0 = 0 := by
      rw [hfirst, hstationary]
      simp
    have hsecond :
        iteratedDerivWithin 2 φ (Set.uIcc (0 : ℝ) 1) ξ =
          delta k ^ (2 : ℕ) * ((iteratedFDeriv ℝ 2 L (xE + ξ • step k)) ![dEk k, dEk k]) := by
      rw [← hessian_apply_inner, real_inner_comm, hessian_def]
      exact iteratedDerivWithin_two_scaledProfile L xE (dEk k) (delta k) ξ
        Metric.isOpen_ball hsegment hBallC2 hξu
    have hTaylor' :
        φ 1 = φ 0 + ((iteratedDeriv 2 φ ξ) / 2) := by
      -- The linear Taylor term vanishes, so only the quadratic remainder remains.
      have hbase :
          φ 1 - taylorWithinEval φ 1 (Set.uIcc (0 : ℝ) 1) 0 1 =
            iteratedDeriv 2 φ ξ / 2 := by
        simpa [pow_two] using hTaylor
      rw [taylorWithinEval_succ, taylor_within_zero_eval] at hbase
      rw [hfirstZero] at hbase
      norm_num at hbase
      linarith
    have hContDiffAtξ : ContDiffAt ℝ 2 φ ξ := hφC2.contDiffAt (Icc_mem_nhds hξ.1 hξ.2)
    have hs : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le zero_le_one] using uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)
    have hsecond' :
        iteratedDeriv 2 φ ξ =
          delta k ^ (2 : ℕ) * ((iteratedFDeriv ℝ 2 L (xE + ξ • step k)) ![dEk k, dEk k]) := by
      calc
        iteratedDeriv 2 φ ξ = iteratedDerivWithin 2 φ (Set.uIcc (0 : ℝ) 1) ξ := by
          symm
          exact iteratedDerivWithin_eq_iteratedDeriv hs hContDiffAtξ hξu
        _ = delta k ^ (2 : ℕ) * ((iteratedFDeriv ℝ 2 L (xE + ξ • step k)) ![dEk k, dEk k]) :=
          hsecond
    refine ⟨ξ, hξ, ?_⟩
    calc
      L (xE + step k) = φ 1 := by
        simp [φ, LineSearch.profile_apply, step]
      _ = φ 0 + iteratedDeriv 2 φ ξ / 2 := hTaylor'
      _ = L xE + ((delta k ^ (2 : ℕ) * ((iteratedFDeriv ℝ 2 L (xE + ξ • step k)) ![dEk k, dEk k])) / 2) := by
        simp [φ, hsecond', LineSearch.profile_zero]
      _ = L xE + (delta k ^ (2 : ℕ) / 2) *
            ((iteratedFDeriv ℝ 2 L (xE + ξ • step k)) ![dEk k, dEk k]) := by
        ring
  rcases Filter.eventually_atTop.1 hTaylorEventually with ⟨N, hN⟩
  let ξ : ℕ → ℝ := fun k ↦
    if hk : N ≤ k then Classical.choose (hN k hk) else 0
  let q : ℕ → ℝ := fun k ↦
    (iteratedFDeriv ℝ 2 L (xE + ξ k • step k)) ![dEk k, dEk k]
  have hξIcc : ∀ k, ξ k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    by_cases hk : N ≤ k
    · have hspec := Classical.choose_spec (hN k hk)
      have hξ_eq : ξ k = Classical.choose (hN k hk) := by
        simp [ξ, hk]
      have hspec' : 0 < ξ k ∧ ξ k < 1 := by
        rw [hξ_eq]
        simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hspec.1
      exact ⟨le_of_lt hspec'.1, le_of_lt hspec'.2⟩
    · simp [ξ, hk]
  have hq_nonpos_eventually : ∀ᶠ k in atTop, q k ∈ Set.Iic (0 : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro k hk
    have hspec := Classical.choose_spec (hN k hk)
    have hkTaylor :
        L (xE + step k) = L xE + (delta k ^ (2 : ℕ) / 2) * q k := by
      simpa [ξ, q, hk] using hspec.2
    have hvalue := h_upper k
    change L (xE + step k) ≤ L xE at hvalue
    have hfactor_pos : 0 < delta k ^ (2 : ℕ) / 2 := by
      have : 0 < delta k := h_delta_pos k
      positivity
    have : q k ≤ 0 := by
      nlinarith [hvalue]
    exact this
  have hz :
      Tendsto (fun k ↦ xE + ξ k • step k) atTop (nhds xE) := by
    have hsmul0 : Tendsto (fun k ↦ ξ k • step k) atTop (nhds (0 : V)) := by
      apply tendsto_zero_iff_norm_tendsto_zero.2
      -- Control the scaled steps by the unscaled norms, using `0 ≤ ξ k ≤ 1`.
      refine squeeze_zero' (Eventually.of_forall fun k ↦ norm_nonneg _) ?_
        (tendsto_zero_iff_norm_tendsto_zero.1 hstep)
      filter_upwards with k
      rcases hξIcc k with ⟨hξ0, hξ1⟩
      have habs : |ξ k| ≤ 1 := by
        rw [abs_of_nonneg hξ0]
        exact hξ1
      calc
        ‖ξ k • step k‖ = |ξ k| * ‖step k‖ := norm_smul _ _
        _ ≤ ‖step k‖ := by
          nlinarith [norm_nonneg (step k)]
    simpa [zero_add] using hsmul0.const_add xE
  have hq_tendsto : Tendsto q atTop (nhds ((iteratedFDeriv ℝ 2 L xE) ![dE, dE])) := by
    have hA := (hC2Base.continuousAt_iteratedFDeriv (k := 2) (by norm_num)).tendsto.comp hz
    have heval : Continuous (fun p : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ V) ℝ × V ↦
        p.1 ![p.2, p.2]) := by fun_prop
    exact heval.continuousAt.tendsto.comp (hA.prodMk_nhds hdEk)
  rw [real_inner_comm, hessian_apply_inner]
  exact isClosed_Iic.mem_of_tendsto hq_tendsto hq_nonpos_eventually

end LineSearch
