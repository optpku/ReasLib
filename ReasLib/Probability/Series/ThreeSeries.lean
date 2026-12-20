/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Series.Bounded
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.Ring
import ReasLib.MeasureTheory.OuterMeasure.BorelCantelli
import ReasLib.Probability.Independence.Measurable

/-!
# Kolmogorov's three-series theorem

For a sequence of independent measurable real random variables, fix a positive
cutoff and truncate each term to zero where its absolute value exceeds the
cutoff. The original partial sums converge almost surely exactly when the
exceedance probabilities are summable, the series of truncated expectations
converges in its given order, and the truncated variances are summable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u}

/-- Truncate a real-valued function to zero where its absolute value exceeds `K`.
Both endpoints of the interval `[-K, K]` are retained. -/
@[expose] def truncateAtAbs (K : ℝ) (f : Ω → ℝ) : Ω → ℝ :=
  Set.indicator {ω | |f ω| ≤ K} f

/-- The absolute cutoff returns the given function value when its absolute value is at most `K`,
and returns zero outside the cutoff. -/
theorem truncateAtAbs_apply (K : ℝ) (f : Ω → ℝ) (ω : Ω) :
    truncateAtAbs K f ω = if |f ω| ≤ K then f ω else 0 := by
  classical
  simp [truncateAtAbs, Set.indicator]

/-- Replacing a real series by an eventually equal one only changes the
limit of its partial sums by a fixed prefix correction. -/
private lemma exists_tendsto_sum_range_of_eventuallyEq
    {x y : ℕ → ℝ} (hxy : ∀ᶠ n in atTop, x n = y n)
    (hy : ∃ s : ℝ,
      Tendsto (fun n : ℕ ↦ Finset.sum (Finset.range n) fun k ↦ y k) atTop (𝓝 s)) :
    ∃ s : ℝ,
      Tendsto (fun n : ℕ ↦ Finset.sum (Finset.range n) fun k ↦ x k) atTop (𝓝 s) := by
  rcases Filter.eventually_atTop.1 hxy with ⟨N, hN⟩
  rcases hy with ⟨s, hs⟩
  let c : ℝ :=
    Finset.sum (Finset.range N) (fun k ↦ x k) -
      Finset.sum (Finset.range N) (fun k ↦ y k)
  have hsum_eq :
      ∀ᶠ n in atTop,
        Finset.sum (Finset.range n) (fun k ↦ x k) =
          c + Finset.sum (Finset.range n) (fun k ↦ y k) := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hxsplit := Finset.sum_range_add_sum_Ico x hn
    have hysplit := Finset.sum_range_add_sum_Ico y hn
    have htail :
        Finset.sum (Finset.Ico N n) (fun k ↦ x k) =
          Finset.sum (Finset.Ico N n) (fun k ↦ y k) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      exact hN k (Finset.mem_Ico.mp hk).1
    -- after index `N`, the two tails agree termwise, so only the prefix differs.
    calc
      Finset.sum (Finset.range n) (fun k ↦ x k)
          = Finset.sum (Finset.range N) (fun k ↦ x k) +
              Finset.sum (Finset.Ico N n) (fun k ↦ x k) := hxsplit.symm
      _ = Finset.sum (Finset.range N) (fun k ↦ x k) +
            Finset.sum (Finset.Ico N n) (fun k ↦ y k) := by rw [htail]
      _ = c + Finset.sum (Finset.range n) (fun k ↦ y k) := by
            rw [hysplit.symm]
            dsimp [c]
            ring
  refine ⟨c + s, ?_⟩
  have hconst :
      Tendsto
        (fun n : ℕ ↦ c + Finset.sum (Finset.range n) (fun k ↦ y k))
        atTop (𝓝 (c + s)) :=
    tendsto_const_nhds.add hs
  exact (tendsto_congr' hsum_eq).2 hconst

/-- If the partial sums converge, then the summands tend
to `0`. -/
private lemma tendsto_zero_of_tendsto_sum_range
    {x : ℕ → ℝ} {s : ℝ}
    (hs :
      Tendsto
        (fun n : ℕ ↦ Finset.sum (Finset.range n) fun k ↦ x k)
        atTop (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ x n) atTop (𝓝 0) := by
  have hshift :
      Tendsto
        (fun n : ℕ ↦ Finset.sum (Finset.range (n + 1)) fun k ↦ x k)
        atTop (𝓝 s) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 hs
  have hsub :
      Tendsto
        (fun n : ℕ ↦
          Finset.sum (Finset.range (n + 1)) (fun k ↦ x k) -
            Finset.sum (Finset.range n) (fun k ↦ x k))
        atTop (𝓝 (s - s)) :=
    hshift.sub hs
  have hsum_eq :
      (fun n : ℕ ↦
        Finset.sum (Finset.range (n + 1)) (fun k ↦ x k) -
          Finset.sum (Finset.range n) (fun k ↦ x k)) =
        fun n ↦ x n := by
    funext n
    rw [Finset.sum_range_succ_sub_sum]
  -- consecutive partial sums differ by exactly the new summand.
  simpa [hsum_eq] using hsub

variable [MeasurableSpace Ω] in
/-- If the large-jump probabilities are not summable, then the large-jump
events occur infinitely often on an almost-sure set by the second Borel--Cantelli lemma. -/
private lemma ae_mem_largeJumpLimsup_of_not_summable_measureReal
    (P : Measure Ω) [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hE_meas : ∀ n, MeasurableSet (E n)) (hE_indep : iIndepSet E P)
    (hE_notSummable : ¬ Summable (fun n : ℕ ↦ P.real (E n))) :
    ∀ᵐ ω ∂P, ω ∈ Filter.limsup E atTop := by
  have hE_tsum : (∑' n : ℕ, P (E n)) = ⊤ := by
    apply not_not.mp
    intro hE_tsum
    -- a finite ENNReal series would make the real masses summable,
    -- contradicting the failure of real-mass summability.
    exact hE_notSummable <| by
      simpa [Measure.real_def] using (ENNReal.summable_toReal hE_tsum)
  have hLimsup_one : P (Filter.limsup E atTop) = 1 := by
    simpa using
      ProbabilityTheory.measure_limsup_eq_one (μ := P) (s := E) hE_meas hE_indep hE_tsum
  have hLimsup_meas : MeasurableSet (Filter.limsup E atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n =>
      MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hE_meas m
  exact (mem_ae_iff_prob_eq_one hLimsup_meas).2 hLimsup_one

/-- Any real sequence converging to `0` is eventually inside the
interval `(-K, K)` for every `K > 0`. -/
private lemma eventually_abs_lt_of_tendsto_zero
    {x : ℕ → ℝ} (K : ℝ) (hK : 0 < K)
    (hx : Tendsto x atTop (𝓝 0)) :
    ∀ᶠ n in atTop, |x n| < K := by
  rcases Metric.tendsto_atTop.1 hx K hK with ⟨N, hN⟩
  refine Filter.eventually_atTop.2 ⟨N, ?_⟩
  intro n hn
  -- in the real metric, `dist (xₙ, 0) < K` is exactly the estimate `|xₙ| < K`.
  simpa [Real.dist_eq] using hN n hn

/-- Along a sample path where the partial sums converge, the
absolute values of the summands are eventually strictly below any positive threshold `K`. -/
private lemma eventually_abs_lt_of_tendsto_sum_range
    (K : ℝ) (hK : 0 < K) (X : ℕ → Ω → ℝ) {ω : Ω}
    (hω :
      ∃ s : ℝ,
        Tendsto
          (fun n : ℕ ↦ Finset.sum (Finset.range n) fun k ↦ X k ω)
          atTop (𝓝 s)) :
    ∀ᶠ n in atTop, |X n ω| < K := by
  rcases hω with ⟨s, hs⟩
  exact eventually_abs_lt_of_tendsto_zero K hK (tendsto_zero_of_tendsto_sum_range hs)

variable [MeasurableSpace Ω]

/-- Almost-sure convergence of the partial sums forces the
real probabilities of jumps with absolute value greater than `K` to be summable. -/
private lemma tailProbSummable_of_ae_tendsto_sum_range
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 < K) (X : ℕ → Ω → ℝ)
    (hX_measurable : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X P)
    (hX_ae :
      ∀ᵐ ω ∂P, ∃ s : ℝ,
        Tendsto
          (fun n : ℕ ↦ Finset.sum (Finset.range n) fun k ↦ X k ω)
          atTop (𝓝 s)) :
    Summable (fun n : ℕ ↦ P.real {ω | K < |X n ω|}) := by
  let E : ℕ → Set Ω := fun n ↦ {ω | K < |X n ω|}
  have hAbs : Measurable (fun x : ℝ ↦ |x|) := by
    simpa only [Real.norm_eq_abs] using
      (continuous_norm : Continuous (fun x : ℝ ↦ ‖x‖)).measurable
  have hE_meas : ∀ n, MeasurableSet (E n) := by
    intro n
    exact measurableSet_lt measurable_const (hAbs.comp (hX_measurable n))
  have hE_indep : iIndepSet E P := by
    -- the large-jump events are measurable coordinatewise threshold preimages of
    -- the independent coordinates.
    simpa [E] using
      iIndepFun.iIndepSet_preimage P X hX_measurable hX_indep
        (fun _ ↦ {x : ℝ | K < |x|})
        (fun _ ↦ measurableSet_lt measurable_const hAbs)
  by_contra hTail
  have hMem :
      ∀ᵐ ω ∂P, ω ∈ Filter.limsup E atTop :=
    ae_mem_largeJumpLimsup_of_not_summable_measureReal P hE_meas hE_indep hTail
  have hNotMem :
      ∀ᵐ ω ∂P, ω ∉ Filter.limsup E atTop := by
    filter_upwards [hX_ae] with ω hω
    -- pathwise convergence makes the large-jump event eventually false, so the
    -- sample point cannot lie in the limsup event.
    have hEventually_lt := eventually_abs_lt_of_tendsto_sum_range K hK X hω
    have hEventually_notMem :
        ∀ᶠ n in atTop, ¬ ω ∈ E n := by
      filter_upwards [hEventually_lt] with n hn
      simpa [E, Set.mem_ofPred_eq] using not_lt_of_ge hn.le
    simpa [Filter.mem_limsup_iff_frequently_mem] using
      (Filter.not_frequently.2 hEventually_notMem)
  have hFalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hMem, hNotMem] with ω hω_mem hω_notMem
    exact hω_notMem hω_mem
  have hNotFalse : ¬ ∀ᵐ ω ∂P, False := by
    rw [ae_iff]
    simp
  exact hNotFalse hFalse

/-- Summable large-jump probabilities make the truncation agree with
the original sequence eventually almost surely. -/
private lemma ae_eventually_truncation_eq_original_of_tailProbSummable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℝ) (X : ℕ → Ω → ℝ)
    (hTail : Summable (fun n : ℕ ↦ P.real {ω | K < |X n ω|})) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      truncateAtAbs K (X n) ω = X n ω := by
  have hAvoid :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ {ω | K < |X n ω|} :=
    MeasureTheory.ae_eventually_notMem_of_summable_measureReal hTail
  filter_upwards [hAvoid] with ω hω
  filter_upwards [hω] with n hn
  have hle : |X n ω| ≤ K := not_lt.mp hn
  -- once the tail event fails, the truncation is definitionally the original term.
  simp [truncateAtAbs_apply, hle]

/-- Kolmogorov's three-series theorem. For independent measurable real random variables and a
positive cutoff, the ordered partial sums converge almost surely if and only if the real
probabilities of exceeding the cutoff are summable, the ordered partial sums of the truncated
expectations converge, and the truncated variances are summable. -/
theorem ae_tendsto_partialSum_iff_three_series
    (P : Measure Ω) [IsProbabilityMeasure P]
    (K : ℝ) (hK : 0 < K) (X : ℕ → Ω → ℝ)
    (hX_measurable : ∀ n, Measurable (X n))
    (hX_indep : iIndepFun X P) :
    (∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 s)) ↔
      Summable (fun n : ℕ ↦ P.real {ω | K < |X n ω|}) ∧
        (∃ s : ℝ, Tendsto
          (fun n : ℕ ↦ ∑ k ∈ Finset.range n, P[truncateAtAbs K (X k)]) atTop (𝓝 s)) ∧
        Summable (fun n : ℕ ↦ Var[truncateAtAbs K (X n); P]) := by
  let Y : ℕ → Ω → ℝ := fun n ↦ truncateAtAbs K (X n)
  let trunc : ℝ → ℝ := fun x ↦ if |x| ≤ K then x else 0
  have hAbs : Measurable (fun x : ℝ ↦ |x|) := by
    simpa only [Real.norm_eq_abs] using
      (continuous_norm : Continuous (fun x : ℝ ↦ ‖x‖)).measurable
  have htrunc_meas : Measurable trunc :=
    measurable_id.piecewise (measurableSet_le hAbs measurable_const) measurable_const
  have hY_eq : Y = (fun n ↦ trunc ∘ X n) := by
    funext n ω
    exact truncateAtAbs_apply K (X n) ω
  have hY_meas : ∀ n, Measurable (Y n) := by
    rw [hY_eq]
    exact fun n ↦ htrunc_meas.comp (hX_measurable n)
  have hY_indep : iIndepFun Y P := by
    rw [hY_eq]
    exact hX_indep.comp (fun _ ↦ trunc) (fun _ ↦ htrunc_meas)
  have hY_bound : ∀ n ω, |Y n ω| ≤ K := by
    intro n ω
    change |truncateAtAbs K (X n) ω| ≤ K
    by_cases hω : |X n ω| ≤ K <;> simp [truncateAtAbs_apply, hω, hK.le]
  constructor
  · intro hX_ae
    have hTail := tailProbSummable_of_ae_tendsto_sum_range P K hK X hX_measurable hX_indep hX_ae
    have hTailEq := ae_eventually_truncation_eq_original_of_tailProbSummable P K X hTail
    have hY_ae : ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ partialSum Y n ω) atTop (𝓝 s) := by
      filter_upwards [hX_ae, hTailEq] with ω hω hEq
      -- Eventual agreement changes the limit only by a fixed prefix correction.
      exact exists_tendsto_sum_range_of_eventuallyEq
        (x := fun n ↦ Y n ω) (y := fun n ↦ X n ω) hEq hω
    have hVar := summable_variance_of_ae_tendsto_partialSum P Y K hY_meas hY_indep hY_bound hY_ae
    have hCentered_ae :=
      ae_tendsto_centeredPartialSum_of_summable_variance P Y K hY_meas hY_indep hY_bound hVar
    have hExp_ae :
        ∀ᵐ ω ∂P, ∃ s : ℝ,
          Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, P[Y k]) atTop (𝓝 s) := by
      filter_upwards [hY_ae, hCentered_ae] with ω hω_trunc hω_centered
      rcases hω_trunc with ⟨sTrunc, hsTrunc⟩
      rcases hω_centered with ⟨sCentered, hsCentered⟩
      refine ⟨sTrunc - sCentered, ?_⟩
      -- Subtract the centered partial sum to recover the deterministic mean partial sum.
      have hsum_eq (n : ℕ) :
          (∑ k ∈ Finset.range n, P[Y k]) =
            partialSum Y n ω - partialSum (fun k ω ↦ Y k ω - P[Y k]) n ω := by
        simp [partialSum, Finset.sum_sub_distrib]
      exact (tendsto_congr' (Filter.Eventually.of_forall hsum_eq)).2 (hsTrunc.sub hsCentered)
    obtain ⟨_, hExp⟩ := hExp_ae.exists
    exact ⟨hTail, hExp, hVar⟩
  · rintro ⟨hTail, hExp, hVar⟩
    have hTrunc_ae := ae_tendsto_partialSum_of_tendsto_mean_and_summable_variance
      P Y K hY_meas hY_indep hY_bound hExp hVar
    have hTailEq := ae_eventually_truncation_eq_original_of_tailProbSummable P K X hTail
    filter_upwards [hTrunc_ae, hTailEq] with ω hTrunc hEq
    exact exists_tendsto_sum_range_of_eventuallyEq
      (x := fun n ↦ X n ω) (y := fun n ↦ Y n ω) (hEq.mono fun _ hn ↦ hn.symm) hTrunc

end

end ProbabilityTheory
