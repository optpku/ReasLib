/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Process.Renewal
public import ReasLib.Probability.Process.Poisson
public import ReasLib.Probability.Independence.IID
public import ReasLib.Probability.Distributions.Exponential
public import ReasLib.Probability.HasLaw
public import ReasLib.MeasureTheory.Measure.Simplex
public import ReasLib.MeasureTheory.Measure.Pi
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Exponential renewal processes

For independent, identically distributed interarrival times with positive
exponential rate, arrival times almost surely increase strictly and tend
to infinity. The increments of the renewal count on a finite time grid
have a product of Poisson laws, with each mean equal to the rate times
the corresponding interval length. This gives independent increments
and identifies the renewal process as a Poisson process.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 5.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Every coordinate of the i.i.d. interarrival sequence has the same
exponential law as the distinguished coordinate `W 0`. -/
theorem interarrival_hasLaw_of_iid_exponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ) (n : ℕ) :
    HasLaw (W n) (expMeasure α) μ := by
  -- Proof comment: identical distribution transports the distinguished exponential law to every
  -- coordinate.
  exact (hW_iid.identDistrib 0 n).hasLaw hW0_law

/-- Every finite prefix of the i.i.d. interarrival sequence has the
finite product of exponential laws as its distribution. -/
theorem iid_exponential_prefix_hasLaw_pi
    (μ : Measure Ω) [IsProbabilityMeasure μ] (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ) (n : ℕ) :
    HasLaw (fun ω ↦ fun i : Fin n ↦ W i ω) (Measure.pi (fun _ : Fin n ↦ expMeasure α)) μ := by
  exact iIndepFun.hasLaw_pi
    (fun i : Fin n ↦ interarrival_hasLaw_of_iid_exponential μ α W hW_iid hW0_law i)
    (hW_iid.iIndepFun.precomp Fin.val_injective)

/-- Every contiguous finite block of the i.i.d. interarrival sequence has
the corresponding finite product exponential law. -/
theorem iid_exponential_contiguous_block_hasLaw_pi
    (μ : Measure Ω) [IsProbabilityMeasure μ] (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ) (a n : ℕ) :
    HasLaw (fun ω ↦ fun i : Fin n ↦ W (a + i) ω)
      (Measure.pi (fun _ : Fin n ↦ expMeasure α)) μ := by
  let Wshift : ℕ → Ω → ℝ := fun i ω ↦ W (a + i) ω
  have hshift_iid : IsIID Wshift μ := by
    refine ⟨hW_iid.iIndepFun.precomp ?_, ?_⟩
    · intro i j hij
      exact Nat.add_left_cancel hij
    · intro i j
      exact hW_iid.identDistrib (a + i) (a + j)
  have hshift0_law : HasLaw (Wshift 0) (expMeasure α) μ := by
    -- Proof comment: the shifted zeroth coordinate is the original coordinate `W a`.
    simpa [Wshift] using interarrival_hasLaw_of_iid_exponential μ α W hW_iid hW0_law a
  -- Proof comment: apply the finite-prefix law to the shifted i.i.d. family.
  simpa [Wshift] using iid_exponential_prefix_hasLaw_pi μ α Wshift hshift_iid hshift0_law n

/-- Every interarrival is almost surely strictly positive under the
exponential-law hypothesis. -/
theorem ae_interarrival_pos_of_iid_exponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    ∀ᵐ ω ∂μ, ∀ n, 0 < W n ω := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have h_pos_exp : ∀ᵐ x ∂expMeasure α, 0 < x := by
    -- Proof comment: the exponential law assigns zero mass to the nonpositive half-line.
    rw [ae_iff]
    have h_nonpos_zero : expMeasure α {x : ℝ | ¬ 0 < x} = 0 := by
      rw [show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext x; simp]
      have h_zero_iff :
          (expMeasure α).real (Set.Iic 0) = 0 ↔ expMeasure α (Set.Iic 0) = 0 :=
        measureReal_eq_zero_iff
      apply h_zero_iff.1
      have h_cdf_real : cdf (expMeasure α) 0 = (expMeasure α).real (Set.Iic 0) :=
        ProbabilityTheory.cdf_eq_real (expMeasure α) 0
      rw [← h_cdf_real]
      have hcdf_zero : cdf (expMeasure α) 0 = 0 := by
        simpa using (ProbabilityTheory.cdf_expMeasure_eq hα 0)
      simpa using hcdf_zero
    simpa using h_nonpos_zero
  refine ae_all_iff.2 fun n ↦ ?_
  have hWn_law := interarrival_hasLaw_of_iid_exponential μ α W hW_iid hW0_law n
  -- Proof comment: transport almost-sure positivity through the law of `W n`.
  exact (hWn_law.ae_iff (by fun_prop)).2 h_pos_exp

/-- The exponential tail above a nonnegative threshold has real mass
`exp (-(θ * t))`. -/
private theorem expMeasure_real_Ioi_eq_exp_of_nonneg {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    (expMeasure θ).real (Set.Ioi t) = Real.exp (-(θ * t)) := by
  rw [measureReal_def, expMeasure_Ioi_eq_exp_of_nonneg hθ ht,
    ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- Rewrite integration against `expMeasure θ` as integration against its
real-valued density. -/
private theorem integralExpMeasure_eq_integral_density {θ : ℝ} (hθ : 0 < θ) {f : ℝ → ℝ} :
    ∫ x, f x ∂expMeasure θ = ∫ x, exponentialPDFReal θ x * f x := by
  -- Proof comment: unfold `expMeasure` as a `withDensity` measure and simplify the scalar density
  -- on `ℝ`.
  rw [expMeasure, gammaMeasure,
    integral_withDensity_eq_integral_toReal_smul (μ := volume) (f := gammaPDF 1 θ)
      (measurable_gammaPDFReal 1 θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [gammaPDF, exponentialPDFReal, gammaPDFReal_nonneg zero_lt_one hθ x, smul_eq_mul]

/-- The exponential tail is multiplicative on nonnegative shifts, which
is the concrete memoryless identity used in the increment-mass computation. -/
private theorem expMeasureRealIoi_add_eq_mul {θ r s : ℝ}
    (hθ : 0 < θ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (expMeasure θ).real (Set.Ioi (r + s)) =
      (expMeasure θ).real (Set.Ioi r) * (expMeasure θ).real (Set.Ioi s) := by
  -- Proof comment: rewrite every tail by the explicit exponential formula, then use
  -- `exp (a + b) = exp a * exp b`.
  rw [expMeasure_real_Ioi_eq_exp_of_nonneg hθ (add_nonneg hr hs)]
  rw [expMeasure_real_Ioi_eq_exp_of_nonneg hθ hr, expMeasure_real_Ioi_eq_exp_of_nonneg hθ hs]
  have hadd : -(θ * (r + s)) = -(θ * r) + -(θ * s) := by
    ring
  rw [hadd, Real.exp_add]

/-- The finite prefix-sum map on `Fin n → ℝ` is measurable. -/
private theorem prefixSum_measurable (n : ℕ) :
    Measurable (fun z : Fin n → ℝ ↦ ∑ i, z i) := by
  -- Proof comment: a finite sum of measurable coordinate projections is measurable.
  refine Finset.measurable_sum Finset.univ ?_
  intro i hi
  exact measurable_pi_apply i

/-- An i.i.d. exponential interarrival sequence almost surely has
strictly increasing arrival times and arrival times diverging to `∞`. -/
private theorem ae_arrivalTime_strictMono_and_tendsto_of_iid_exponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    ∀ᵐ ω ∂μ,
      StrictMono (fun n ↦ arrivalTime W n ω) ∧
        Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  -- Local instance justification (proof-local temporary data): The interarrival law transports the positive-rate exponential probability measure to μ; probability-space integration and singleton-mass inference require this derived evidence.
  letI : IsProbabilityMeasure μ := hW0_law.isProbabilityMeasure
  let F : ℝ → ℝ := Set.indicator (Set.Ioi (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  let Y : ℕ → Ω → ℝ := fun n ω ↦ F (W n ω)
  have hF_meas : Measurable F := by
    -- Proof comment: the large-gap indicator is measurable because `Ioi 1` is measurable.
    simpa [F] using (measurable_indicator_const_iff (1 : ℝ)).2 measurableSet_Ioi
  have hF_law : HasLaw F (Measure.map F (expMeasure α)) (expMeasure α) := by
    exact
      (show MeasurePreserving F (expMeasure α) (Measure.map F (expMeasure α)) from
        ⟨hF_meas, rfl⟩).hasLaw
  have hF_integrable : Integrable F (expMeasure α) := by
    -- Proof comment: the large-gap indicator is bounded by the constant `1`.
    simpa [F] using (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
  have hY_iIndep : iIndepFun Y μ := by
    -- Proof comment: independence is preserved under measurable postcomposition.
    simpa [Y, Function.comp_def] using hW_iid.iIndepFun.comp (fun _ ↦ F) (fun _ ↦ hF_meas)
  have hY_ident : ∀ n, IdentDistrib (Y n) (Y 0) μ μ := by
    -- Proof comment: each large-gap indicator has the same law because the interarrivals are
    -- identically distributed.
    intro n
    simpa [Y, Function.comp_def] using (hW_iid.identDistrib n 0).comp hF_meas
  have hY0_ident : IdentDistrib (Y 0) F μ (expMeasure α) := by
    have hY0_law : HasLaw (Y 0) (Measure.map F (expMeasure α)) μ := by
      -- Proof comment: push the law of `W 0` forward through the indicator map `F`.
      simpa [Y] using hF_law.fun_comp hW0_law
    exact hY0_law.identDistrib hF_law
  have hY0_integrable : Integrable (Y 0) μ := by
    -- Proof comment: integrability transfers across identical distribution.
    exact hY0_ident.integrable_iff.2 hF_integrable
  have hY0_expectation : μ[Y 0] = Real.exp (-(α : ℝ)) := by
    have hα_real : 0 < (α : ℝ) := by
      exact_mod_cast hα
    -- Proof comment: the mean of the large-gap indicator is the exponential tail probability
    -- `P[W 0 > 1] = exp (-α)`.
    calc
      μ[Y 0] = ∫ x, F x ∂expMeasure α := by
        simpa [Y] using hW0_law.integral_comp hF_meas.aestronglyMeasurable
      _ = (expMeasure α).real (Set.Ioi (1 : ℝ)) := by
        simp [F, integral_indicator_const, measurableSet_Ioi, smul_eq_mul]
      _ = Real.exp (-((α : ℝ) * 1)) := by
        rw [expMeasure_real_Ioi_eq_exp_of_nonneg hα_real zero_le_one]
      _ = Real.exp (-(α : ℝ)) := by ring_nf
  have hY0_expectation_pos : 0 < μ[Y 0] := by
    rw [hY0_expectation]
    exact Real.exp_pos _
  have hY_limit :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y i ω) / n) atTop
        (𝓝 (μ[Y 0])) := by
    -- Proof comment: apply the strong law to the i.i.d. indicator process.
    exact ProbabilityTheory.strong_law_ae_real Y hY0_integrable
      (fun i j hij ↦ hY_iIndep.indepFun hij) hY_ident
  have hW_pos : ∀ᵐ ω ∂μ, ∀ n, 0 < W n ω :=
    ae_interarrival_pos_of_iid_exponential μ α W hW_iid hW0_law hα
  filter_upwards [hW_pos, hY_limit] with ω hW_pos_ω hY_limit_ω
  refine ⟨?_, ?_⟩
  · -- Proof comment: strictly positive interarrivals force strict growth of the arrival-time
    -- partial sums.
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rw [arrivalTime_succ]
    exact lt_add_of_pos_right _ (hW_pos_ω n)
  · -- Route correction: instead of summing the exponential interarrivals directly, compare them
    -- with the count of gaps larger than `1`. The strong law yields a positive linear frequency of
    -- such gaps, and each such gap contributes at least `1` to the arrival-time sum.
    have hYsum_le_arrival :
        ∀ n, (∑ i ∈ Finset.range n, Y i ω) ≤ arrivalTime W n ω := by
      intro n
      calc
        ∑ i ∈ Finset.range n, Y i ω ≤ ∑ i ∈ Finset.range n, W i ω := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          by_cases hlarge : (1 : ℝ) < W i ω
          · have hbound : (1 : ℝ) ≤ W i ω := le_of_lt hlarge
            simpa [Y, F, hlarge] using hbound
          · have hnonneg : 0 ≤ W i ω := (hW_pos_ω i).le
            simpa [Y, F, hlarge] using hnonneg
        _ = arrivalTime W n ω := by
          simp [arrivalTime]
    have hhalf_pos : 0 < μ[Y 0] / 2 := by
      linarith
    have hhalf_lt : μ[Y 0] / 2 < μ[Y 0] := by
      linarith
    have havg_eventually :
        ∀ᶠ n : ℕ in atTop, μ[Y 0] / 2 < (∑ i ∈ Finset.range n, Y i ω) / n := by
      -- Proof comment: the strong-law limit is positive, so the empirical frequency is
      -- eventually bounded below by half of that limit.
      exact hY_limit_ω.eventually (Ioi_mem_nhds hhalf_lt)
    have hlinear_le_sumY :
        (fun n : ℕ ↦ (μ[Y 0] / 2) * (n : ℝ)) ≤ᶠ[atTop] fun n ↦ ∑ i ∈ Finset.range n, Y i ω := by
      -- Proof comment: multiply the eventual lower bound on empirical frequencies by `n`.
      filter_upwards [havg_eventually] with n hn
      by_cases hzero : n = 0
      · subst hzero
        simp
      · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hzero)
        exact le_of_lt ((lt_div_iff₀ hn_pos).mp hn)
    have hlinear_tendsto :
        Tendsto (fun n : ℕ ↦ (μ[Y 0] / 2) * (n : ℝ)) atTop atTop := by
      -- Proof comment: a positive multiple of `n` still diverges to `∞`.
      exact Filter.Tendsto.const_mul_atTop' hhalf_pos tendsto_natCast_atTop_atTop
    have harrival_lower :
        (fun n : ℕ ↦ (μ[Y 0] / 2) * (n : ℝ)) ≤ᶠ[atTop] fun n ↦ arrivalTime W n ω := by
      filter_upwards [hlinear_le_sumY] with n hn
      exact le_trans hn (hYsum_le_arrival n)
    -- Proof comment: eventual domination by a divergent linear function forces the arrival times
    -- themselves to diverge to `∞`.
    exact tendsto_atTop_mono' atTop harrival_lower hlinear_tendsto

/-- An i.i.d. exponential interarrival sequence almost surely has
strictly increasing arrival times. -/
theorem ae_arrivalTime_strictMono_of_iid_exponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    ∀ᵐ ω ∂μ, StrictMono (fun n ↦ arrivalTime W n ω) := by
  filter_upwards [ae_interarrival_pos_of_iid_exponential μ α W hW_iid hW0_law hα] with ω hω
  -- Proof comment: strictly positive interarrivals force strict growth of the arrival-time
  -- partial sums.
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [arrivalTime_succ]
  exact lt_add_of_pos_right _ (hω n)

/-- An i.i.d. exponential interarrival sequence almost surely has arrival
times diverging to `∞`. -/
theorem ae_arrivalTime_tendsto_of_iid_exponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop := by
  filter_upwards
    [ae_arrivalTime_strictMono_and_tendsto_of_iid_exponential μ α W hW_iid hW0_law hα]
    with ω hω
  -- Proof comment: the combined almost-sure statement already contains the required divergence.
  exact hω.2

/-- After splitting off coordinate `0` from a finite function, the second
component is exactly the successor tail. -/
private theorem piFinSuccAbove_zero_snd_eq_tail
    {m : ℕ} :
    Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) 0 =
      fun x : Fin (m + 1) → ℕ ↦ fun i : Fin m ↦ x i.succ := by
  funext x i
  rfl

/-- After splitting off coordinate `0` from a real-valued finite block,
the second component is exactly the successor tail. -/
private theorem piFinSuccAbove_zero_snd_eq_tail_real
    {m : ℕ} :
    Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0 =
      fun x : Fin (m + 1) → ℝ ↦ fun i : Fin m ↦ x i.succ := by
  funext x i
  rfl

/-- After splitting off the last coordinate from a finite block tuple,
the second component is exactly the prefix obtained via `Fin.castSucc`. -/
private theorem piFinSuccAbove_last_snd_eq_castSucc
    {m : ℕ} :
    Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m) =
      fun x : Fin (m + 1) → ℝ ↦ fun i : Fin m ↦ x i.castSucc := by
  funext x i
  -- Proof comment: removing the terminal coordinate leaves precisely the `castSucc` prefix.
  simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def]

/-- Every singleton fiber of the finite increment vector is
null-measurable. The route passes through measurable modifications of the interarrivals, because
`HasLaw` only gives almost-everywhere measurability of the coordinates. -/
private theorem renewalIncrementFinGrid_singletonFiber_nullMeasurable_of_iid_exponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    {m : ℕ} (u : Fin (m + 1) → NNReal) (k : Fin m → ℕ) :
    NullMeasurableSet
      ({ω |
          (fun i : Fin m ↦
            renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω) = k})
      μ := by
  let Wm : ℕ → Ω → ℝ :=
    fun n ↦ (interarrival_hasLaw_of_iid_exponential μ α W hW_iid hW0_law n).aemeasurable.mk (W n)
  have hWm_meas : ∀ n, Measurable (Wm n) := by
    intro n
    -- Proof comment: each measurable modification is the `mk` representative of the corresponding
    -- interarrival coordinate.
    exact (interarrival_hasLaw_of_iid_exponential μ α W hW_iid hW0_law n).aemeasurable.measurable_mk
  let f : Ω → Fin m → ℕ := fun ω i ↦
    renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω
  let fm : Ω → Fin m → ℕ := fun ω i ↦
    renewalProcess Wm (u i.succ) ω - renewalProcess Wm (u i.castSucc) ω
  have hfm_meas : Measurable fm := by
    refine measurable_pi_lambda _ fun i ↦ ?_
    have hpair :
        Measurable
          (fun ω ↦
            (renewalProcess Wm (u i.succ) ω, renewalProcess Wm (u i.castSucc) ω)) :=
      (renewalProcess_measurable Wm hWm_meas (u i.succ)).prodMk
        (renewalProcess_measurable Wm hWm_meas (u i.castSucc))
    have hsub : Measurable (fun p : ℕ × ℕ ↦ p.1 - p.2) := measurable_of_countable _
    -- Proof comment: subtraction on `ℕ × ℕ` is measurable because the domain is countable.
    exact hsub.comp hpair
  have hf_ae_eq : f =ᵐ[μ] fm := by
    have hWm_ae :
        ∀ᵐ ω ∂μ, ∀ n : ℕ, W n ω = Wm n ω := by
      refine ae_all_iff.2 fun n ↦ ?_
      exact (interarrival_hasLaw_of_iid_exponential μ α W hW_iid hW0_law n).aemeasurable.ae_eq_mk
    filter_upwards [hWm_ae] with ω hω
    funext i
    have harrival : ∀ n : ℕ, arrivalTime W n ω = arrivalTime Wm n ω := by
      intro n
      simp [arrivalTime, hω]
    have hpath :
        ∀ t : NNReal, renewalProcess W t ω = renewalProcess Wm t ω := by
      intro t
      have hgood_iff :
          (0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) ↔
            (0 < arrivalTime Wm 1 ω ∧ Tendsto (fun n ↦ arrivalTime Wm n ω) atTop atTop) := by
        constructor
        · intro hgood
          refine ⟨?_, ?_⟩
          · simpa [harrival 1] using hgood.1
          · simpa [funext harrival] using hgood.2
        · intro hgood
          refine ⟨?_, ?_⟩
          · simpa [harrival 1] using hgood.1
          · simpa [funext harrival] using hgood.2
      have hraw :
          renewalCount W t ω = renewalCount Wm t ω := by
        have hset :
            ({n : ℕ | t < arrivalTime W (n + 1) ω} : Set ℕ) =
              {n : ℕ | t < arrivalTime Wm (n + 1) ω} := by
          ext n
          change (t : ℝ) < arrivalTime W (n + 1) ω ↔ (t : ℝ) < arrivalTime Wm (n + 1) ω
          rw [harrival (n + 1)]
        rw [renewalCount, renewalCount, hset]
      by_cases hgood :
          0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop
      · have hgoodm :
            0 < arrivalTime Wm 1 ω ∧ Tendsto (fun n ↦ arrivalTime Wm n ω) atTop atTop :=
          hgood_iff.mp hgood
        by_cases h1 :
            0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop
        · by_cases h2 :
              0 < arrivalTime Wm 1 ω ∧ Tendsto (fun n ↦ arrivalTime Wm n ω) atTop atTop
          · -- Proof comment: on genuine renewal paths for both sequences, the public count uses
            -- the raw branch, and the raw counts already agree.
            have hw0 : 0 < W 0 ω := by
              simpa [arrivalTime_succ, arrivalTime_zero] using h1.1
            have hwm0 : 0 < Wm 0 ω := by
              simpa [arrivalTime_succ, arrivalTime_zero] using h2.1
            simpa [renewalProcess, arrivalTime_succ, arrivalTime_zero, h1, h2, hraw,
              hw0, hwm0]
          · exact (h2 hgoodm).elim
        · exact (h1 hgood).elim
      · have hgoodm :
            ¬ (0 < arrivalTime Wm 1 ω ∧ Tendsto (fun n ↦ arrivalTime Wm n ω) atTop atTop) :=
          by
            intro hcontra
            exact hgood (hgood_iff.mpr hcontra)
        by_cases h1 :
            0 < arrivalTime W 1 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop
        · exact (hgood h1).elim
        · by_cases h2 :
              0 < arrivalTime Wm 1 ω ∧ Tendsto (fun n ↦ arrivalTime Wm n ω) atTop atTop
          · exact (hgoodm h2).elim
          · -- Proof comment: off the genuine-renewal event, both public representatives are reset
            -- to the zero process.
            have hbad0 :
                ¬ (0 < W 0 ω ∧ Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop) := by
              simpa [arrivalTime_succ, arrivalTime_zero] using h1
            have hbadm0 :
                ¬ (0 < Wm 0 ω ∧ Tendsto (fun n ↦ arrivalTime Wm n ω) atTop atTop) := by
              simpa [arrivalTime_succ, arrivalTime_zero] using h2
            simpa [renewalProcess, arrivalTime_succ, arrivalTime_zero, hbad0, hbadm0]
    -- Proof comment: once the whole interarrival path agrees pointwise, the public renewal count
    -- agrees at every time, hence so does the finite increment vector.
    simpa [f, fm, hpath (u i.succ), hpath (u i.castSucc)]
  have hf_ae : AEMeasurable f μ := hfm_meas.aemeasurable.congr hf_ae_eq.symm
  -- Proof comment: an a.e.-measurable countable-valued map has null-measurable singleton fibers.
  simpa [f, Set.preimage, Set.setOf_eq_eq_singleton] using
    hf_ae.nullMeasurableSet_preimage (measurableSet_singleton k)

/-- Splitting the first `K + l + 1` interarrivals into the prefix block
`W 0, ..., W (K - 1)` and the contiguous block `W K, ..., W (K + l)` gives the corresponding
product exponential law. -/
private theorem prefixBlockPairHasLawOfIidExponential
    (μ : Measure Ω) [IsProbabilityMeasure μ] (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α)
    (K l : ℕ) :
    HasLaw
      (fun ω ↦ ((fun i : Fin K ↦ W i ω), fun i : Fin (l + 1) ↦ W (K + i) ω))
      ((Measure.pi (fun _ : Fin K ↦ expMeasure α)).prod
        (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α))) μ := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  let e₁ : (Fin (K + (l + 1)) → ℝ) ≃ᵐ ((Fin K ⊕ Fin (l + 1)) → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (K + (l + 1)) ↦ ℝ) finSumFinEquiv).symm
  let e₂ : ((Fin K ⊕ Fin (l + 1)) → ℝ) ≃ᵐ (Fin K → ℝ) × (Fin (l + 1) → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin K ⊕ Fin (l + 1) ↦ ℝ)
  have hFullLaw :
      HasLaw
        (fun ω ↦ fun i : Fin (K + (l + 1)) ↦ W i ω)
        (Measure.pi (fun _ : Fin (K + (l + 1)) ↦ expMeasure α)) μ :=
    iid_exponential_prefix_hasLaw_pi μ α W hW_iid hW0_law (K + (l + 1))
  have hReindexLaw :
      HasLaw
        e₁
        (Measure.pi (fun _ : Fin K ⊕ Fin (l + 1) ↦ expMeasure α))
        (Measure.pi (fun _ : Fin (K + (l + 1)) ↦ expMeasure α)) := by
    -- Proof comment: reindex the first `K + l + 1` coordinates by the canonical
    -- `Fin K ⊕ Fin (l + 1) ≃ Fin (K + l + 1)` equivalence.
    exact
      ((measurePreserving_piCongrLeft
        (fun _ : Fin (K + (l + 1)) ↦ expMeasure α)
        finSumFinEquiv).symm).hasLaw
  have hSplitLaw :
      HasLaw
        e₂
        ((Measure.pi (fun _ : Fin K ↦ expMeasure α)).prod
          (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)))
        (Measure.pi (fun _ : Fin K ⊕ Fin (l + 1) ↦ expMeasure α)) := by
    -- Proof comment: after reindexing, separate the sum-indexed function space into its prefix
    -- and tail components once.
    exact
      (measurePreserving_sumPiEquivProdPi
        (fun _ : Fin K ⊕ Fin (l + 1) ↦ expMeasure α)).hasLaw
  refine (hSplitLaw.fun_comp (hReindexLaw.fun_comp hFullLaw)).congr ?_
  filter_upwards [] with ω
  apply Prod.ext
  · funext i
    -- Proof comment: the left component is exactly the first `K` coordinates.
    change W (Fin.castAdd (l + 1) i) ω = W i ω
    rfl
  · funext i
    -- Proof comment: the right component is the contiguous block starting at coordinate `K`.
    change W (Fin.natAdd K i) ω = W (K + i) ω
    rfl

/-- Subtracting the residual gap from the first coordinate of a block
tuple transports the shifted relative strip to the zero-anchored strip. -/
private theorem relativeBlockStrip_headShift_preimage_eq_zeroAnchored
    (l : ℕ) (r d : ℝ) (hr : 0 ≤ r) (hd : 0 ≤ d) :
    let shiftHead : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ :=
      fun y ↦ Function.update y 0 (y 0 - r)
    shiftHead ⁻¹'
        {z : Fin (l + 1) → ℝ |
          0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧ d < ∑ i : Fin (l + 1), z i} =
      {y : Fin (l + 1) → ℝ |
        r < y 0 ∧ (∑ i : Fin l, y i.castSucc) ≤ r + d ∧ r + d < ∑ i : Fin (l + 1), y i} := by
  classical
  dsimp
  cases l with
  | zero =>
      ext y
      change
        (0 < Function.update y 0 (y 0 - r) 0 ∧
            (∑ i : Fin 0, Function.update y 0 (y 0 - r) i.castSucc) ≤ d ∧
            d < ∑ i : Fin 1, Function.update y 0 (y 0 - r) i) ↔
          (r < y 0 ∧ (∑ i : Fin 0, y i.castSucc) ≤ r + d ∧ r + d < ∑ i : Fin 1, y i)
      -- Proof comment: in dimension `1`, the prefix sums vanish and only the shifted head
      -- coordinate remains.
      simp [hd]
      intro hy0
      constructor
      · intro hyd
        refine ⟨?_, ?_⟩
        · linarith [hr, hd]
        · linarith
      · rintro ⟨_, hyd⟩
        linarith
  | succ l =>
      ext y
      let shiftHead : Fin (Nat.succ (Nat.succ l)) → ℝ := Function.update y 0 (y 0 - r)
      have hhead : shiftHead 0 = y 0 - r := by
        simp [shiftHead]
      have hsucc :
          ∀ i : Fin (Nat.succ l), shiftHead i.succ = y i.succ := by
        intro i
        simp [shiftHead]
      have htailSucc :
          ∑ i : Fin (Nat.succ l), shiftHead i.succ =
            ∑ i : Fin (Nat.succ l), y i.succ := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        exact hsucc i
      have htotal :
          ∑ i : Fin (Nat.succ (Nat.succ l)), shiftHead i =
            ∑ i : Fin (Nat.succ (Nat.succ l)), y i - r := by
        have hsumShift :
            ∑ i : Fin (Nat.succ (Nat.succ l)), shiftHead i =
              shiftHead 0 + ∑ i : Fin (Nat.succ l), shiftHead i.succ := by
          simpa [add_comm, add_left_comm, add_assoc] using Fin.sum_univ_succ shiftHead
        have hsumY :
            ∑ i : Fin (Nat.succ (Nat.succ l)), y i =
              y 0 + ∑ i : Fin (Nat.succ l), y i.succ := by
          simpa [add_comm, add_left_comm, add_assoc] using Fin.sum_univ_succ y
        -- Proof comment: the head update only subtracts `r` from coordinate `0`; all successor
        -- coordinates stay unchanged.
        rw [hsumShift, hsumY, hhead, htailSucc]
        ring
      have hlast :
          shiftHead (Fin.last (Nat.succ l)) = y (Fin.last (Nat.succ l)) := by
        have hne : (0 : Fin (Nat.succ (Nat.succ l))) ≠ Fin.last (Nat.succ l) := by
          simpa using (Fin.castSucc_ne_last (0 : Fin (Nat.succ l)))
        -- Proof comment: once the block has at least two coordinates, the head shift leaves the
        -- terminal coordinate unchanged.
        simp [shiftHead, hne]
      have hprefix :
          ∑ i : Fin (Nat.succ l), shiftHead i.castSucc =
            ∑ i : Fin (Nat.succ l), y i.castSucc - r := by
        have hsumShift :
            ∑ i : Fin (Nat.succ (Nat.succ l)), shiftHead i =
              ∑ i : Fin (Nat.succ l), shiftHead i.castSucc +
                shiftHead (Fin.last (Nat.succ l)) := by
          simpa [add_comm, add_left_comm, add_assoc] using Fin.sum_univ_castSucc shiftHead
        have hsumY :
            ∑ i : Fin (Nat.succ (Nat.succ l)), y i =
              ∑ i : Fin (Nat.succ l), y i.castSucc + y (Fin.last (Nat.succ l)) := by
          simpa [add_comm, add_left_comm, add_assoc] using Fin.sum_univ_castSucc y
        -- Proof comment: the shift lowers the total block sum by `r` and keeps the last
        -- coordinate fixed, so the prefix sum lowers by exactly `r`.
        linarith
      change
        (0 < shiftHead 0 ∧
            (∑ i : Fin (Nat.succ l), shiftHead i.castSucc) ≤ d ∧
            d < ∑ i : Fin (Nat.succ (Nat.succ l)), shiftHead i) ↔
          (r < y 0 ∧
            (∑ i : Fin (Nat.succ l), y i.castSucc) ≤ r + d ∧
            r + d < ∑ i : Fin (Nat.succ (Nat.succ l)), y i)
      constructor
      · rintro ⟨hy0, hyprefix, hsum⟩
        -- Proof comment: rewrite the shifted head, prefix sum, and total sum once, then finish by
        -- linear arithmetic.
        have hy0' : 0 < y 0 - r := by simpa [hhead] using hy0
        have hyprefix' : ∑ i : Fin (Nat.succ l), y i.castSucc - r ≤ d := by
          simpa [hprefix] using hyprefix
        have hsum' : d < ∑ i : Fin (Nat.succ (Nat.succ l)), y i - r := by
          simpa [htotal] using hsum
        refine ⟨?_, ?_, ?_⟩
        · linarith
        · linarith
        · linarith
      · rintro ⟨hy0, hyprefix, hsum⟩
        -- Proof comment: the converse direction uses the same three rewrite identities.
        have hy0' : 0 < y 0 - r := by
          linarith
        have hyprefix' : ∑ i : Fin (Nat.succ l), y i.castSucc - r ≤ d := by
          linarith
        have hsum' : d < ∑ i : Fin (Nat.succ (Nat.succ l)), y i - r := by
          linarith
        have hy0'' : 0 < shiftHead 0 := by
          simpa [hhead] using hy0'
        have hyprefix'' : ∑ i : Fin (Nat.succ l), shiftHead i.castSucc ≤ d := by
          simpa [hprefix] using hyprefix'
        have hsum'' : d < ∑ i : Fin (Nat.succ (Nat.succ l)), shiftHead i := by
          simpa [htotal] using hsum'
        exact ⟨hy0'', hyprefix'', hsum''⟩

/-- After splitting off the terminal coordinate of a zero-anchored strip
with at least two coordinates, the remaining prefix is exactly the `castSucc` block. -/
private theorem zeroAnchoredBlockStrip_piFinLast_preimage_eq_succ
    (l : ℕ) (d : ℝ) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 2) ↦ ℝ) (Fin.last (l + 1))).symm ⁻¹'
        {z : Fin (l + 2) → ℝ |
          0 < z 0 ∧ (∑ i : Fin (l + 1), z i.castSucc) ≤ d ∧ d < ∑ i : Fin (l + 2), z i}) =
      {p : ℝ × (Fin (l + 1) → ℝ) |
        0 < p.2 0 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i} := by

  ext p
  rcases p with ⟨x, y⟩
  have hprefix :
      (∑ i : Fin (l + 1),
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 2) ↦ ℝ) (Fin.last (l + 1))).symm
            (x, y)) i.castSucc) =
        ∑ i : Fin (l + 1), y i := by
    -- Proof comment: after splitting off the last coordinate, the `castSucc` prefix is exactly
    -- the remaining `Fin (l + 1)` block.
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.snoc_castSucc]
  have htotal :
      (∑ i : Fin (l + 2),
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 2) ↦ ℝ) (Fin.last (l + 1))).symm
            (x, y)) i) =
        ∑ i : Fin (l + 1), y i + x := by
    -- Proof comment: the total block sum is the prefix sum plus the split terminal coordinate.
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.snoc_castSucc,
      Fin.snoc_last, add_comm, add_left_comm, add_assoc] using
      (Fin.sum_univ_castSucc (f := Fin.snoc y x))
  -- Proof comment: once the prefix and total sums are normalized, the transported strip is the
  -- explicit last-split head/tail region.
  simp [Set.mem_preimage, Set.mem_setOf_eq, hprefix, htotal, add_comm, add_left_comm, add_assoc]

/-- For a fixed tail, the zero-anchored head section is the single tail
set `Ioi (d - ∑ i, y i)` exactly on the simplex branch `∑ i, y i ≤ d`. -/
private theorem zeroAnchoredBlockStrip_headSection_eq
    (l : ℕ) (d : ℝ) (y : Fin l → ℝ) :
    (fun x : ℝ ↦ (x, y)) ⁻¹'
        {p : ℝ × (Fin l → ℝ) | 0 < p.1 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i} =
      if hsum : ∑ i, y i ≤ d then Set.Ioi (d - ∑ i, y i) else ∅ := by
  ext x
  by_cases hsum : ∑ i, y i ≤ d
  · constructor
    · intro hx
      change (x, y) ∈
          {p : ℝ × (Fin l → ℝ) | 0 < p.1 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i} at hx
      simp only [Set.mem_setOf_eq] at hx
      have hx' : d - ∑ i, y i < x := by
        linarith [hx.2.2]
      simpa [hsum] using hx'
    · intro hx
      have hx' : d - ∑ i, y i < x := by
        simpa [hsum] using hx
      have hx0 : 0 < x := by
        linarith
      have hxd : d < x + ∑ i, y i := by
        linarith
      change (x, y) ∈
          {p : ℝ × (Fin l → ℝ) | 0 < p.1 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i}
      simp [hx0, hsum, hxd]
  · simp [Set.mem_preimage, Set.mem_setOf_eq, hsum]

/-- The one-dimensional section of the zero-anchored strip has the
explicit exponential tail mass on the simplex branch and vanishes off that branch. -/
private theorem zeroAnchoredBlockStrip_headSection_real
    {α : ℝ} (hα : 0 < α) (l : ℕ) (d : ℝ) (y : Fin l → ℝ) :
    (expMeasure α).real
      ((fun x : ℝ ↦ (x, y)) ⁻¹'
        {p : ℝ × (Fin l → ℝ) | 0 < p.1 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i}) =
      if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0 := by
  -- Proof comment: first identify the section as a single exponential tail on the active simplex
  -- branch, and as the empty set off that branch.
  rw [zeroAnchoredBlockStrip_headSection_eq]
  by_cases hsum : ∑ i, y i ≤ d
  · have hdiff_nonneg : 0 ≤ d - ∑ i, y i := sub_nonneg.mpr hsum
    simp [hsum, expMeasure_real_Ioi_eq_exp_of_nonneg hα hdiff_nonneg]
  · simp [hsum]

/-- The finite product exponential law on `Fin n` is the ambient volume
measure with density given by the coordinatewise product of exponential densities. -/
private theorem piExpMeasureFin_eq_withDensity_exponentialDensity
    {α : ℝ} (hα : 0 < α) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ expMeasure α) =
      volume.withDensity
        (fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal α (x i))) := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have hpdf : exponentialPDF α = gammaPDF 1 α := by
    funext x
    rfl
  let g : Fin n → ℝ → ENNReal := fun _ ↦ exponentialPDF α
  let hfinite : ∀ i : Fin n, IsFiniteMeasure (volume.withDensity (g i)) := fun _ ↦ by
    -- Proof comment: each coordinate density is definitionally the exponential law, hence finite.
    dsimp only [g]
    rw [hpdf]
    change IsFiniteMeasure (expMeasure α)
    infer_instance
  -- Proof comment: package the finite product of one-dimensional exponential laws as a single
  -- `withDensity` measure via the existing finite-dimensional product-density lemma.
  have hpi :
      Measure.pi (fun i ↦ volume.withDensity (g i)) =
        volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, g i (x i)) := by
    exact
      @Measure.pi_fin_withDensity n g
        (fun _ ↦ (measurable_exponentialPDFReal α).ennreal_ofReal) hfinite
  rw [expMeasure, gammaMeasure]
  -- Proof comment: after unfolding `expMeasure`, the remaining density is definitionally the
  -- exponential density.
  have hpi' :
      Measure.pi (fun _ : Fin n ↦ volume.withDensity (gammaPDF 1 α)) =
        volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, exponentialPDF α (x i)) := by
    simpa only [g, hpdf] using hpi
  calc
    Measure.pi (fun _ : Fin n ↦ volume.withDensity (gammaPDF 1 α))
        = volume.withDensity (fun x : Fin n → ℝ ↦ ∏ i : Fin n, exponentialPDF α (x i)) := hpi'
    _ =
        volume.withDensity
          (fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal α (x i))) := by
            refine withDensity_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
            simpa [exponentialPDF] using
              (ENNReal.ofReal_prod_of_nonneg
                (s := Finset.univ)
                (f := fun i : Fin n ↦ exponentialPDFReal α (x i))
                (fun i _ ↦ exponentialPDFReal_nonneg hα (x i))).symm

/-- Integrate against the `Fin n` product exponential law by multiplying
with the explicit coordinatewise density against ambient volume. -/
private theorem integralPiExpMeasureFin_eq_integral_density
    {α : ℝ} (hα : 0 < α) {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    ∫ x, f x ∂(Measure.pi (fun _ : Fin n ↦ expMeasure α)) =
      ∫ x, (∏ i : Fin n, exponentialPDFReal α (x i)) * f x := by
  have hprod_meas :
      Measurable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, exponentialPDFReal α (x i)) := by
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_exponentialPDFReal α).comp (continuous_apply i).measurable
  -- Proof comment: rewrite the product exponential law as a single `withDensity` measure, then
  -- collapse the real-valued density factor pointwise.
  rw [piExpMeasureFin_eq_withDensity_exponentialDensity hα]
  rw [integral_withDensity_eq_integral_toReal_smul (μ := volume)
    (f := fun x : Fin n → ℝ ↦ ENNReal.ofReal (∏ i : Fin n, exponentialPDFReal α (x i)))
    hprod_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards with x
  have hnonneg : 0 ≤ ∏ i : Fin n, exponentialPDFReal α (x i) := by
    refine Finset.prod_nonneg fun i _ ↦ ?_
    exact exponentialPDFReal_nonneg hα (x i)
  simp [hnonneg, smul_eq_mul]

/-- The transported head-tail zero-anchored strip is measurable. -/
private theorem measurableSet_zeroAnchoredHeadTailStrip
    (l : ℕ) (d : ℝ) :
    MeasurableSet
      {p : ℝ × (Fin l → ℝ) | 0 < p.1 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i} := by
  have htailSum : Measurable (fun p : ℝ × (Fin l → ℝ) ↦ ∑ i : Fin l, p.2 i) :=
    (prefixSum_measurable l).comp measurable_snd
  have htotal : Measurable (fun p : ℝ × (Fin l → ℝ) ↦ p.1 + ∑ i : Fin l, p.2 i) :=
    measurable_fst.add htailSum
  -- Proof comment: each coordinate inequality is measurable because the head coordinate and tail
  -- sum are measurable real-valued functions.
  refine (measurable_fst measurableSet_Ioi).inter ?_
  refine (htailSum measurableSet_Iic).inter ?_
  exact htotal measurableSet_Ioi

/-- In the one-dimensional base case, the zero-anchored strip mass is
the single exponential tail appearing on the right-hand side of the section formula. -/
private theorem zeroAnchoredBlockStrip_realMass_eq_tailIntegral_zero
    {α : ℝ} (hα : 0 < α) (d : ℝ) :
    (Measure.pi (fun _ : Fin 1 ↦ expMeasure α)).real
      {z : Fin 1 → ℝ | 0 < z 0 ∧ (∑ i : Fin 0, z i.castSucc) ≤ d ∧
          d < ∑ i : Fin 1, z i} =
        ∫ y : Fin 0 → ℝ,
          (if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0)
          ∂(Measure.pi (fun _ : Fin 0 ↦ expMeasure α)) := by
  let strip : Set (Fin 1 → ℝ) :=
    {z : Fin 1 → ℝ | 0 < z 0 ∧ (∑ i : Fin 0, z i.castSucc) ≤ d ∧ d < ∑ i : Fin 1, z i}
  let ray : Set ℝ := if hd : 0 ≤ d then Set.Ioi d else ∅
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hem :
      MeasurePreserving e (Measure.pi (fun _ : Fin 1 ↦ expMeasure α)) (expMeasure α) := by
    simpa [e] using measurePreserving_piUnique (fun _ : Fin 1 ↦ expMeasure α)
  have htransport : e ⁻¹' ray = strip := by
    ext z
    -- Proof comment: on `Fin 1`, the unique coordinate is both the head and the total sum.
    by_cases hd : 0 ≤ d
    · constructor
      · intro hz
        have hz' : d < z 0 := by simpa [ray, e, hd] using hz
        have hpos : 0 < z 0 := by linarith
        simpa [strip, hd] using ⟨hpos, hz'⟩
      · intro hz
        have hz' : d < z 0 := by simpa [strip, hd] using hz.2
        simpa [ray, e, hd] using hz'
    · simp [ray, strip, e, hd]
  have hray_meas : MeasurableSet ray := by
    by_cases hd : 0 ≤ d
    · simp [ray, hd]
    · simp [ray, hd]
  have hmeasure :
      (Measure.pi (fun _ : Fin 1 ↦ expMeasure α)) strip = (expMeasure α) ray := by
    calc
      (Measure.pi (fun _ : Fin 1 ↦ expMeasure α)) strip
          = (Measure.pi (fun _ : Fin 1 ↦ expMeasure α)) (e ⁻¹' ray) := by
              rw [htransport]
      _ = Measure.map e (Measure.pi (fun _ : Fin 1 ↦ expMeasure α)) ray := by
            rw [Measure.map_apply e.measurable hray_meas]
      _ = (expMeasure α) ray := by
            rw [hem.map_eq]
  by_cases hd : 0 ≤ d
  · have hray_eq : ray = Set.Ioi d := by simp [ray, hd]
    have hpi0_univ : (Measure.pi (fun _ : Fin 0 ↦ expMeasure α)).real Set.univ = 1 := by
      rw [measureReal_def]
      simp
    -- Proof comment: for `d ≥ 0`, the strip is exactly the tail event `{x > d}` under the
    -- unique-coordinate equivalence.
    rw [measureReal_def, hmeasure, hray_eq, ← measureReal_def,
      expMeasure_real_Ioi_eq_exp_of_nonneg hα hd]
    simpa [hd, hpi0_univ]
  · have hray_eq : ray = ∅ := by
      simp [ray, hd]
    have hd_not : ¬ 0 ≤ d := hd
    -- Proof comment: for `d < 0`, both the strip and the right-hand integrand vanish.
    rw [measureReal_def, hmeasure, hray_eq]
    simp [hd_not]

/-- The real mass of the zero-anchored strip is the outer tail integral
of the explicit one-dimensional head-section mass. -/
private theorem zeroAnchoredBlockStrip_realMass_eq_tailIntegral
    {α : ℝ} (hα : 0 < α) (l : ℕ) (d : ℝ) :
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)).real
      {z : Fin (l + 1) → ℝ | 0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧
          d < ∑ i : Fin (l + 1), z i} =
        ∫ y : Fin l → ℝ,
          (if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0)
          ∂(Measure.pi (fun _ : Fin l ↦ expMeasure α)) := by
  cases l with
  | zero =>
      simpa using zeroAnchoredBlockStrip_realMass_eq_tailIntegral_zero hα d
  | succ l =>
      let μtail : Measure (Fin (l + 1) → ℝ) :=
        Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)
      let μprod : Measure (ℝ × (Fin (l + 1) → ℝ)) := (expMeasure α).prod μtail
      let strip : Set (Fin (l + 2) → ℝ) :=
        {z : Fin (l + 2) → ℝ |
          0 < z 0 ∧ (∑ i : Fin (l + 1), z i.castSucc) ≤ d ∧ d < ∑ i : Fin (l + 2), z i}
      let headTailSet : Set (ℝ × (Fin (l + 1) → ℝ)) :=
        {p : ℝ × (Fin (l + 1) → ℝ) | 0 < p.2 0 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i}
      let e : (ℝ × (Fin (l + 1) → ℝ)) ≃ᵐ (Fin (l + 2) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (l + 2) ↦ ℝ) (Fin.last (l + 1))).symm
      -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
      letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα


      have hem :
          MeasurePreserving e μprod (Measure.pi (fun _ : Fin (l + 2) ↦ expMeasure α)) := by
        simpa [e, μtail, μprod] using
          ((measurePreserving_piFinSuccAbove
            (fun _ : Fin (l + 2) ↦ expMeasure α) (Fin.last (l + 1))).symm)
      have htransport : e ⁻¹' strip = headTailSet := by
        -- Proof comment: the `Fin.last` split turns the `castSucc` prefix into the full tail block.
        simpa [e, strip, headTailSet] using zeroAnchoredBlockStrip_piFinLast_preimage_eq_succ l d
      have htransport_symm : e.symm ⁻¹' headTailSet = strip := by
        -- Proof comment: invert the `Fin.last` transport once so measurability can be read on the
        -- original strip without any further rewrites.
        ext z
        have hz := Set.ext_iff.mp htransport (e.symm z)
        simpa [Set.mem_preimage] using hz.symm
      have hheadTail : MeasurableSet headTailSet := by
        have hprefixHead : Measurable (fun p : ℝ × (Fin (l + 1) → ℝ) ↦ p.2 0) :=
          (measurable_pi_apply 0).comp measurable_snd
        have htailSum :
            Measurable (fun p : ℝ × (Fin (l + 1) → ℝ) ↦ ∑ i : Fin (l + 1), p.2 i) :=
          (prefixSum_measurable (l + 1)).comp measurable_snd
        have htotal :
            Measurable (fun p : ℝ × (Fin (l + 1) → ℝ) ↦ p.1 + ∑ i : Fin (l + 1), p.2 i) :=
          measurable_fst.add htailSum
        -- Proof comment: after the `Fin.last` split, the positivity test lives on the first
        -- prefix coordinate `y 0`, while the other inequalities depend on the total tail sum.
        refine (hprefixHead measurableSet_Ioi).inter ?_
        refine (htailSum measurableSet_Iic).inter ?_
        exact htotal measurableSet_Ioi
      have hstrip : MeasurableSet strip := by
        rw [← htransport_symm]
        exact hheadTail.preimage e.symm.measurable
      have hindicator :
          Integrable (headTailSet.indicator (fun _ : ℝ × (Fin (l + 1) → ℝ) ↦ (1 : ℝ))) μprod := by
        -- Proof comment: the transported strip lives inside a finite product probability space.
        exact
          (integrableOn_const (μ := μprod) (s := headTailSet) (measure_ne_top _ _)).integrable_indicator
            hheadTail
      have h_pos_exp : ∀ᵐ x ∂expMeasure α, 0 < x := by
        rw [ae_iff]
        have h_nonpos_zero : expMeasure α {x : ℝ | ¬ 0 < x} = 0 := by
          rw [show {x : ℝ | ¬ 0 < x} = Set.Iic 0 by ext x; simp]
          have h_zero_iff :
              (expMeasure α).real (Set.Iic 0) = 0 ↔ expMeasure α (Set.Iic 0) = 0 :=
            measureReal_eq_zero_iff
          apply h_zero_iff.1
          have h_cdf_real : cdf (expMeasure α) 0 = (expMeasure α).real (Set.Iic 0) :=
            ProbabilityTheory.cdf_eq_real (expMeasure α) 0
          rw [← h_cdf_real]
          simpa using (ProbabilityTheory.cdf_expMeasure_eq hα 0)
        simpa using h_nonpos_zero
      have htail_pos_ae : ∀ᵐ y ∂μtail, 0 < y 0 := by
        let hevalLaw :
            HasLaw (Function.eval (0 : Fin (l + 1))) (expMeasure α) μtail :=
          (measurePreserving_eval
            (fun _ : Fin (l + 1) ↦ expMeasure α) (0 : Fin (l + 1))).hasLaw
        simpa using (hevalLaw.ae_iff (by fun_prop)).2 h_pos_exp
      have hsection_real :
          ∀ y : Fin (l + 1) → ℝ,
            (expMeasure α).real ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet) =
              if hy0 : 0 < y 0 then
                if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0
              else 0 := by
        intro y
        by_cases hy0 : 0 < y 0
        · have hsection_eq :
            ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet) =
              ((fun x : ℝ ↦ (x, y)) ⁻¹'
                {p : ℝ × (Fin (l + 1) → ℝ) |
                  0 < p.1 ∧ (∑ i, p.2 i) ≤ d ∧ d < p.1 + ∑ i, p.2 i}) := by
              ext x
              constructor
              · intro hx
                change 0 < y 0 ∧ (∑ i, y i) ≤ d ∧ d < x + ∑ i, y i at hx
                change 0 < x ∧ (∑ i, y i) ≤ d ∧ d < x + ∑ i, y i
                rcases hx with ⟨_, hsum, hupper⟩
                have hx0 : 0 < x := by
                  linarith
                exact ⟨hx0, hsum, hupper⟩
              · intro hx
                change 0 < y 0 ∧ (∑ i, y i) ≤ d ∧ d < x + ∑ i, y i
                change 0 < x ∧ (∑ i, y i) ≤ d ∧ d < x + ∑ i, y i at hx
                exact ⟨hy0, hx.2.1, hx.2.2⟩
          -- Proof comment: once `y 0 > 0`, the transported head section is the same tail ray as
          -- in the zero-anchored section formula.
          rw [hsection_eq, zeroAnchoredBlockStrip_headSection_real hα (l + 1) d y]
          simp [hy0]
        · have hsection_eq : ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet) = ∅ := by
            ext x
            simp [headTailSet, hy0]
          simp [hsection_eq, hy0]
      have hsection_indicator :
          ∀ y : Fin (l + 1) → ℝ,
            ∫ x, headTailSet.indicator (fun _ : ℝ × (Fin (l + 1) → ℝ) ↦ (1 : ℝ)) (x, y)
                ∂expMeasure α =
              (expMeasure α).real ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet) := by
        intro y
        have hsection_eq :
            (fun x : ℝ ↦
              headTailSet.indicator (fun _ : ℝ × (Fin (l + 1) → ℝ) ↦ (1 : ℝ)) (x, y)) =
              ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
          -- Proof comment: at fixed `y`, the product-space indicator is exactly the indicator of
          -- the one-dimensional head fiber.
          funext x
          simp [Set.indicator, Set.mem_preimage]
        have hsection_meas : MeasurableSet ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet) := by
          exact hheadTail.preimage (by fun_prop)
        simpa [hsection_eq, Pi.one_def] using
          (integral_indicator_one
            (μ := expMeasure α)
            (s := ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet))
            hsection_meas)
      -- Proof comment: transport the strip to the last-coordinate product space, apply Fubini
      -- once, then rewrite the one-dimensional head fibers by the closed section formula.
      calc
        (Measure.pi (fun _ : Fin (l + 2) ↦ expMeasure α)).real strip =
            ∫ z, strip.indicator (fun _ : Fin (l + 2) → ℝ ↦ (1 : ℝ)) z
              ∂(Measure.pi (fun _ : Fin (l + 2) ↦ expMeasure α)) := by
              simpa only [Pi.one_def] using
                (integral_indicator_one
                  (μ := Measure.pi (fun _ : Fin (l + 2) ↦ expMeasure α))
                  (s := strip)
                  hstrip).symm
        _ =
            ∫ p, strip.indicator (fun _ : Fin (l + 2) → ℝ ↦ (1 : ℝ)) (e p) ∂μprod := by
              rw [← hem.integral_comp' (strip.indicator (fun _ : Fin (l + 2) → ℝ ↦ (1 : ℝ)))]
        _ =
            ∫ p, headTailSet.indicator (fun _ : ℝ × (Fin (l + 1) → ℝ) ↦ (1 : ℝ)) p ∂μprod := by
              refine integral_congr_ae <| Filter.Eventually.of_forall fun p ↦ ?_
              by_cases hp : p ∈ headTailSet
              · have hpe : e p ∈ strip := by
                  have hp' : p ∈ e ⁻¹' strip := by
                    rw [htransport]
                    exact hp
                  simpa [Set.mem_preimage] using hp'
                simp [Set.indicator, hp, hpe]
              · have hpe : e p ∉ strip := by
                  intro hpe
                  have hp' : p ∈ e ⁻¹' strip := by
                    simpa [Set.mem_preimage] using hpe
                  exact hp (by rw [htransport] at hp'; exact hp')
                simp [Set.indicator, hp, hpe]
        _ =
            ∫ y, ∫ x,
              headTailSet.indicator (fun _ : ℝ × (Fin (l + 1) → ℝ) ↦ (1 : ℝ)) (x, y)
                ∂expMeasure α ∂μtail := by
              rw [integral_prod_symm _ hindicator]
        _ = ∫ y, (expMeasure α).real ((fun x : ℝ ↦ (x, y)) ⁻¹' headTailSet) ∂μtail := by
              refine integral_congr_ae <| Filter.Eventually.of_forall hsection_indicator
        _ =
            ∫ y : Fin (l + 1) → ℝ,
              if hy0 : 0 < y 0 then
                if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0
              else 0 ∂μtail := by
              refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
              simpa using hsection_real y
        _ =
            ∫ y : Fin (l + 1) → ℝ,
              (if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0) ∂μtail := by
              refine integral_congr_ae ?_
              filter_upwards [htail_pos_ae] with y hy
              simp [hy]

/-- Multiplying the tail product density with the head-section mass
collapses to the constant Poisson factor times the simplex indicator. -/
private theorem tailDensity_mul_headSection_eq_simplexIndicator
    {α : ℝ} (hα : 0 < α) {l : ℕ} {d : ℝ} (hd : 0 ≤ d) (y : Fin l → ℝ) :
    (∏ i : Fin l, exponentialPDFReal α (y i)) *
        (if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0) =
      Real.exp (-(α * d)) * (α : ℝ) ^ l *
        Set.indicator
          {z : Fin l → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ d}
          (fun _ : Fin l → ℝ ↦ (1 : ℝ)) y := by
  by_cases hsum : ∑ i, y i ≤ d
  · by_cases hnonneg : ∀ i, 0 ≤ y i
    · have hy_mem :
          y ∈ {z : Fin l → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ d} := ⟨hnonneg, hsum⟩
      have hpdf :
          ∏ i : Fin l, exponentialPDFReal α (y i) =
            (α : ℝ) ^ l * Real.exp (-(α * ∑ i : Fin l, y i)) := by
        -- Proof comment: on the simplex branch every coordinate density is the positive
        -- exponential kernel `α * exp (-(α * y i))`, so the product factors into the constant
        -- `α^l` and the exponential of the summed exponent.
        calc
          ∏ i : Fin l, exponentialPDFReal α (y i)
              = ∏ i : Fin l, (α * Real.exp (-(α * y i))) := by
                  refine Finset.prod_congr rfl ?_
                  intro i hi
                  simp [exponentialPDFReal, gammaPDFReal, hnonneg i]
          _ = (∏ _ : Fin l, α) * ∏ i : Fin l, Real.exp (-(α * y i)) := by
                rw [Finset.prod_mul_distrib]
          _ = (α : ℝ) ^ l * ∏ i : Fin l, Real.exp (-(α * y i)) := by
                simp
          _ = (α : ℝ) ^ l * Real.exp (∑ i : Fin l, -(α * y i)) := by
                rw [← Real.exp_sum]
          _ = (α : ℝ) ^ l * Real.exp (-(α * ∑ i : Fin l, y i)) := by
                have hsum_exp :
                    ∑ i : Fin l, -(α * y i) = -(α * ∑ i : Fin l, y i) := by
                  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
                rw [hsum_exp]
      have hmain :
          (∏ i : Fin l, exponentialPDFReal α (y i)) *
              Real.exp (-(α * (d - ∑ i : Fin l, y i))) =
            Real.exp (-(α * d)) * (α : ℝ) ^ l := by
        calc
          (∏ i : Fin l, exponentialPDFReal α (y i)) *
              Real.exp (-(α * (d - ∑ i : Fin l, y i)))
            =
              ((α : ℝ) ^ l * Real.exp (-(α * ∑ i : Fin l, y i))) *
                Real.exp (-(α * (d - ∑ i : Fin l, y i))) := by
                  rw [hpdf]
          _ =
              (α : ℝ) ^ l *
                (Real.exp (-(α * ∑ i : Fin l, y i)) *
                  Real.exp (-(α * (d - ∑ i : Fin l, y i)))) := by
                    ring
          _ =
              (α : ℝ) ^ l * Real.exp (-(α * d)) := by
                rw [← Real.exp_add]
                congr 2
                ring
          _ = Real.exp (-(α * d)) * (α : ℝ) ^ l := by
                ring
      simpa [hsum, Set.indicator_of_mem hy_mem] using hmain
    · have hy_not_mem :
          y ∉ {z : Fin l → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ d} := by
        simp [Set.mem_setOf_eq, hsum, hnonneg]
      push_neg at hnonneg
      rcases hnonneg with ⟨i, hi_neg⟩
      have hpdf_zero : exponentialPDFReal α (y i) = 0 := by
        simp [exponentialPDFReal, gammaPDFReal, hi_neg]
      -- Proof comment: a negative coordinate forces one exponential density factor to vanish, so
      -- the whole product density is zero while the simplex indicator is off.
      have hprod_zero : ∏ j : Fin l, exponentialPDFReal α (y j) = 0 := by
        simpa using
          (Finset.prod_eq_zero (s := Finset.univ) (i := i) (by simp) hpdf_zero)
      simpa [hsum, Set.indicator_of_notMem hy_not_mem, hprod_zero]
  · have hy_not_mem :
        y ∉ {z : Fin l → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ d} := by
      simp [Set.mem_setOf_eq, hsum]
    -- Proof comment: outside the simplex branch, both the head-section term and the indicator
    -- vanish immediately.
    simpa [hsum, Set.indicator_of_notMem hy_not_mem]

/-- The real mass of the zero-anchored strip is the explicit Poisson
weight attached to the singleton `{l}`. -/
private theorem zeroAnchoredBlockStrip_real_eq_poissonWeight
    {α : ℝ} (hα : 0 < α) (l : ℕ) (d : NNReal) :
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)).real
      {z : Fin (l + 1) → ℝ | 0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧
          d < ∑ i : Fin (l + 1), z i} =
        Real.exp (-(α * d)) * (α : ℝ) ^ l * (d : ℝ) ^ l / (Nat.factorial l : ℝ) := by
  have hd : 0 ≤ (d : ℝ) := d.2
  let simplex : Set (Fin l → ℝ) :=
    {z : Fin l → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ d}

  calc
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)).real
        {z : Fin (l + 1) → ℝ | 0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧
            d < ∑ i : Fin (l + 1), z i}
      =
        ∫ y : Fin l → ℝ,
          (if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0)
          ∂(Measure.pi (fun _ : Fin l ↦ expMeasure α)) := by
          simpa using zeroAnchoredBlockStrip_realMass_eq_tailIntegral hα l d
    _ =
        ∫ y : Fin l → ℝ,
          (∏ i : Fin l, exponentialPDFReal α (y i)) *
            (if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0) := by
          rw [integralPiExpMeasureFin_eq_integral_density hα
            (f := fun y : Fin l → ℝ ↦
              if hsum : ∑ i, y i ≤ d then Real.exp (-(α * (d - ∑ i, y i))) else 0)]
    _ =
        ∫ y : Fin l → ℝ,
          Real.exp (-(α * d)) * (α : ℝ) ^ l *
            Set.indicator simplex (fun _ : Fin l → ℝ ↦ (1 : ℝ)) y := by
          refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
          simpa [simplex] using tailDensity_mul_headSection_eq_simplexIndicator hα hd y
    _ =
        Real.exp (-(α * d)) * (α : ℝ) ^ l *
          ∫ y : Fin l → ℝ, Set.indicator simplex (fun _ : Fin l → ℝ ↦ (1 : ℝ)) y := by
          rw [integral_const_mul]
    _ =
        Real.exp (-(α * d)) * (α : ℝ) ^ l * volume.real simplex := by
          have hindicator :
              ∫ y : Fin l → ℝ, Set.indicator simplex (fun _ : Fin l → ℝ ↦ (1 : ℝ)) y =
                volume.real simplex := by
            simpa only [Pi.one_def] using
              (integral_indicator_one
                (μ := (volume : Measure (Fin l → ℝ)))
                (s := simplex)
                (measurableSet_positiveSimplex l (d : ℝ)))
          rw [hindicator]
    _ =
        Real.exp (-(α * d)) * (α : ℝ) ^ l * ((d : ℝ) ^ l / (Nat.factorial l : ℝ)) := by
          rw [volumeReal_positiveSimplex_eq_pow_div_factorial l d hd]
    _ =
        Real.exp (-(α * d)) * (α : ℝ) ^ l * (d : ℝ) ^ l / (Nat.factorial l : ℝ) := by
          ring

/-- The zero-anchored strip has exactly the singleton mass of the
Poisson law with parameter `α * d`. -/
private theorem zeroAnchoredBlockStrip_mass_eq_poissonSingleton
    {α : ℝ} (hα : 0 < α) (l : ℕ) (d : NNReal) :
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)).real
      {z : Fin (l + 1) → ℝ | 0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧
          d < ∑ i : Fin (l + 1), z i} =
        (poissonMeasure (Real.toNNReal α * d)).real ({l} : Set ℕ) := by
  have hPoissonSingleton :
      (poissonMeasure (Real.toNNReal α * d)).real ({l} : Set ℕ) =
        poissonPMFReal (Real.toNNReal α * d) l := by
    -- Proof comment: a singleton real mass is the to-real of the corresponding Poisson PMF
    -- weight.
    rw [measureReal_def, poissonMeasure_singleton]
    exact ENNReal.toReal_ofReal poissonPMFReal_nonneg
  -- Proof comment: rewrite the singleton Poisson mass to the explicit PMF weight and compare it
  -- directly with the closed strip-mass formula.
  rw [measureReal_def]
  calc
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)).real
        {z : Fin (l + 1) → ℝ | 0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧
            d < ∑ i : Fin (l + 1), z i}
      =
        Real.exp (-(α * d)) * (α : ℝ) ^ l * (d : ℝ) ^ l / (Nat.factorial l : ℝ) := by
          simpa using zeroAnchoredBlockStrip_real_eq_poissonWeight hα l d
    _ = poissonPMFReal (Real.toNNReal α * d) l := by
          have hαnn : ((Real.toNNReal α : NNReal) : ℝ) = α := by
            simp [Real.toNNReal, max_eq_left (le_of_lt hα)]
          rw [poissonPMFReal, NNReal.coe_mul, hαnn, mul_pow]
          ring
    _ = (poissonMeasure (Real.toNNReal α * d)).real ({l} : Set ℕ) := hPoissonSingleton.symm

/-- The zero-anchored strip is measurable under the finite product
exponential law. -/
private theorem measurableSet_zeroAnchoredBlockStrip
    (l : ℕ) (d : ℝ) :
    MeasurableSet
      {z : Fin (l + 1) → ℝ | 0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧
          d < ∑ i : Fin (l + 1), z i} := by
  have hhead : Measurable (fun z : Fin (l + 1) → ℝ ↦ z 0) := measurable_pi_apply 0
  have htail :
      Measurable (fun z : Fin (l + 1) → ℝ ↦ ∑ i : Fin l, z i.castSucc) := by
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i.castSucc
  have htotal : Measurable (fun z : Fin (l + 1) → ℝ ↦ ∑ i : Fin (l + 1), z i) :=
    prefixSum_measurable (l + 1)
  -- Proof comment: each strip inequality is the preimage of a measurable half-line under a
  -- coordinate sum map.
  refine (hhead measurableSet_Ioi).inter ?_
  refine (htail measurableSet_Iic).inter ?_
  exact htotal measurableSet_Ioi

/-- Translating the first coordinate of the finite exponential product
law by `r` multiplies the mass of sets supported on `{z | 0 < z 0}` by the exponential tail
factor `exp (-α r)`. -/
private theorem expProductHeadShift_measure_eq_expFactor_mul
    {α : ℝ} (hα : 0 < α) (l : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (s : Set (Fin (l + 1) → ℝ)) (hs : MeasurableSet s)
    (hs_head : s ⊆ {z : Fin (l + 1) → ℝ | 0 < z 0}) :
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α))
      ((fun y : Fin (l + 1) → ℝ ↦ Function.update y 0 (y 0 - r)) ⁻¹' s) =
      ENNReal.ofReal (Real.exp (-(α * r))) *
        (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)) s := by
  let shiftVec : Fin (l + 1) → ℝ := Function.update (0 : Fin (l + 1) → ℝ) 0 (-r)
  let e : (Fin (l + 1) → ℝ) ≃ᵐ (Fin (l + 1) → ℝ) := MeasurableEquiv.addRight shiftVec
  let density : (Fin (l + 1) → ℝ) → ENNReal :=
    fun x ↦ ENNReal.ofReal (∏ i : Fin (l + 1), exponentialPDFReal α (x i))
  have hdensity : Measurable density := by
    -- Proof comment: the product exponential density is a finite product of measurable
    -- coordinatewise densities.
    exact
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_exponentialPDFReal α).comp (continuous_apply i).measurable).ennreal_ofReal
  have hshift :
      (fun y : Fin (l + 1) → ℝ ↦ Function.update y 0 (y 0 - r)) = fun y ↦ e y := by
    -- Proof comment: subtracting `r` from the zeroth coordinate is just right-translation by the
    -- vector `(-r, 0, ..., 0)`.
    funext y
    ext i
    by_cases hi : i = 0
    · subst hi
      simp [e, shiftVec, sub_eq_add_neg]
    · simp [e, shiftVec, hi]
  have hmapVolume :
      MeasurePreserving e (volume : Measure (Fin (l + 1) → ℝ)) volume := by
    -- Proof comment: ambient volume is translation invariant on the finite-dimensional function
    -- space.
    simpa [e] using
      (measurePreserving_add_right
        (μ := (volume : Measure (Fin (l + 1) → ℝ))) shiftVec)
  have hdensity_shift :
      ∀ y ∈ s,
        density (e.symm y) =
          ENNReal.ofReal (Real.exp (-(α * r))) * density y := by
    intro y hy
    have hy_head : 0 < y 0 := hs_head hy
    have hy0_nonneg : 0 ≤ y 0 := le_of_lt hy_head
    have hyr_nonneg : 0 ≤ y 0 + r := by
      linarith
    have hsymm :
        e.symm y = y + Function.update (0 : Fin (l + 1) → ℝ) 0 r := by
      -- Proof comment: the inverse translation adds back the removed gap in the zeroth
      -- coordinate.
      ext i
      by_cases hi : i = 0
      · subst hi
        simp [e, shiftVec]
      · simp [e, shiftVec, hi]
    have hheadDensity :
        exponentialPDFReal α (y 0 + r) =
          Real.exp (-(α * r)) * exponentialPDFReal α (y 0) := by
      calc
        exponentialPDFReal α (y 0 + r)
          = α * Real.exp (-(α * (y 0 + r))) := by
              simp [exponentialPDFReal, gammaPDFReal, hyr_nonneg]
        _ = α * (Real.exp (-(α * r)) * Real.exp (-(α * y 0))) := by
              congr 1
              rw [show -(α * (y 0 + r)) = -(α * r) + -(α * y 0) by ring, Real.exp_add]
        _ = Real.exp (-(α * r)) * exponentialPDFReal α (y 0) := by
              rw [show exponentialPDFReal α (y 0) = α * Real.exp (-(α * y 0)) by
                simp [exponentialPDFReal, gammaPDFReal, hy0_nonneg]]
              ring
    have htail :
        ∏ i : Fin l, exponentialPDFReal α ((e.symm y) i.succ) =
          ∏ i : Fin l, exponentialPDFReal α (y i.succ) := by
      -- Proof comment: the head translation leaves all tail coordinates unchanged.
      rw [hsymm]
      refine Finset.prod_congr rfl ?_
      intro i hi
      simp [shiftVec]
    have hprod :
        ∏ i : Fin (l + 1), exponentialPDFReal α ((e.symm y) i) =
          Real.exp (-(α * r)) * ∏ i : Fin (l + 1), exponentialPDFReal α (y i) := by
      -- Proof comment: after separating the zeroth coordinate, only the head density picks up
      -- the exponential factor.
      rw [hsymm, Fin.prod_univ_succ, Fin.prod_univ_succ]
      calc
        exponentialPDFReal α ((y + Function.update (0 : Fin (l + 1) → ℝ) 0 r) 0) *
            ∏ i : Fin l, exponentialPDFReal α ((y + Function.update (0 : Fin (l + 1) → ℝ) 0 r) i.succ)
          = exponentialPDFReal α (y 0 + r) *
              ∏ i : Fin l, exponentialPDFReal α (y i.succ) := by
                simp [shiftVec]
        _ = (Real.exp (-(α * r)) * exponentialPDFReal α (y 0)) *
              ∏ i : Fin l, exponentialPDFReal α (y i.succ) := by
                rw [hheadDensity]
        _ = Real.exp (-(α * r)) *
              (exponentialPDFReal α (y 0) * ∏ i : Fin l, exponentialPDFReal α (y i.succ)) := by
                ring
    have hprod_nonneg : 0 ≤ ∏ i : Fin (l + 1), exponentialPDFReal α (y i) := by
      refine Finset.prod_nonneg fun i _ ↦ exponentialPDFReal_nonneg hα (y i)
    have hexp_nonneg : 0 ≤ Real.exp (-(α * r)) := (Real.exp_pos _).le
    -- Proof comment: cast the real-valued density identity to `ENNReal` once the nonnegativity
    -- of both factors is known.
    simpa [density, ENNReal.ofReal_mul, hexp_nonneg, hprod_nonneg] using
      congrArg ENNReal.ofReal hprod
  rw [hshift, ← Measure.map_apply e.measurable hs]
  calc
    Measure.map e (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)) s
      = Measure.map e (volume.withDensity density) s := by
          rw [piExpMeasureFin_eq_withDensity_exponentialDensity hα]
    _ = (volume.withDensity (fun y : Fin (l + 1) → ℝ ↦ density (e.symm y))) s := by
          rw [Measure.map_withDensity_of_volumePreserving e hmapVolume density hdensity]
    _ =
        ∫⁻ y in s, density (e.symm y) ∂(volume : Measure (Fin (l + 1) → ℝ)) := by
          rw [withDensity_apply _ hs]
    _ =
        ∫⁻ y in s, ENNReal.ofReal (Real.exp (-(α * r))) * density y
          ∂(volume : Measure (Fin (l + 1) → ℝ)) := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem hs] with y hy
          exact hdensity_shift y hy
    _ =
        ENNReal.ofReal (Real.exp (-(α * r))) *
          ∫⁻ y, density y ∂((volume : Measure (Fin (l + 1) → ℝ)).restrict s) := by
          simpa using
            (lintegral_const_mul'
              (μ := (volume : Measure (Fin (l + 1) → ℝ)).restrict s)
              (ENNReal.ofReal (Real.exp (-(α * r)))) density ENNReal.ofReal_ne_top)
    _ =
        ENNReal.ofReal (Real.exp (-(α * r))) *
          (volume.withDensity density) s := by
          rw [withDensity_apply _ hs]
    _ =
        ENNReal.ofReal (Real.exp (-(α * r))) *
          (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)) s := by
          rw [piExpMeasureFin_eq_withDensity_exponentialDensity hα]

/-- Under the product exponential law, the relative strip with residual
gap `r` has mass equal to the exponential tail above `r` times the matching Poisson singleton
mass. -/
private theorem relativeBlockStrip_mass_eq_headGap_mass_mul_poissonSingleton
    {α : ℝ} (hα : 0 < α) (l : ℕ) (r : ℝ) (hr : 0 ≤ r) (d : NNReal) :
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)).real
      {y : Fin (l + 1) → ℝ |
        r < y 0 ∧ (∑ i : Fin l, y i.castSucc) ≤ r + d ∧ r + d < ∑ i : Fin (l + 1), y i} =
      (expMeasure α).real (Set.Ioi r) *
        (poissonMeasure (Real.toNNReal α * d)).real ({l} : Set ℕ) := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα

  let zeroStrip : Set (Fin (l + 1) → ℝ) :=
    {z : Fin (l + 1) → ℝ | 0 < z 0 ∧ (∑ i : Fin l, z i.castSucc) ≤ d ∧
        d < ∑ i : Fin (l + 1), z i}
  have hzero_meas : MeasurableSet zeroStrip := measurableSet_zeroAnchoredBlockStrip l d
  have hzero_head : zeroStrip ⊆ {z : Fin (l + 1) → ℝ | 0 < z 0} := by
    intro z hz
    exact hz.1
  have hshift :
      ((fun y : Fin (l + 1) → ℝ ↦ Function.update y 0 (y 0 - r)) ⁻¹' zeroStrip) =
        {y : Fin (l + 1) → ℝ |
          r < y 0 ∧ (∑ i : Fin l, y i.castSucc) ≤ r + d ∧
            r + d < ∑ i : Fin (l + 1), y i} := by
    simpa [zeroStrip] using relativeBlockStrip_headShift_preimage_eq_zeroAnchored l r d hr d.2
  have hfactor :
      (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α))
        (((fun y : Fin (l + 1) → ℝ ↦ Function.update y 0 (y 0 - r)) ⁻¹' zeroStrip)) =
        ENNReal.ofReal (Real.exp (-(α * r))) *
          (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)) zeroStrip :=
    expProductHeadShift_measure_eq_expFactor_mul hα l r hr zeroStrip hzero_meas hzero_head
  have hmul_ne_top :
      ENNReal.ofReal (Real.exp (-(α * r))) *
          (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)) zeroStrip ≠ ⊤ := by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hexp_nonneg : 0 ≤ Real.exp (-(α * r)) := (Real.exp_pos _).le
  -- Proof comment: rewrite the relative strip as the first-coordinate head shift of the
  -- zero-anchored strip, then apply the closed zero-anchored singleton-mass formula.
  rw [← hshift, measureReal_def, hfactor, ENNReal.toReal_mul, ENNReal.toReal_ofReal hexp_nonneg,
    expMeasure_real_Ioi_eq_exp_of_nonneg hα hr]
  simpa [zeroStrip, measureReal_def] using zeroAnchoredBlockStrip_mass_eq_poissonSingleton hα l d

/-- The relative-strip factorization also holds at the level of the
actual product measure, not only after taking `Measure.real`. -/
private theorem relativeBlockStrip_measure_eq_headGap_measure_mul_poissonSingleton
    {α : NNReal} (hα : 0 < α) (l : ℕ) (r : ℝ) (hr : 0 ≤ r) (d : NNReal) :
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α))
      {y : Fin (l + 1) → ℝ |
        r < y 0 ∧ (∑ i : Fin l, y i.castSucc) ≤ r + d ∧ r + d < ∑ i : Fin (l + 1), y i} =
      (expMeasure α) (Set.Ioi r) * poissonMeasure (α * d) ({l} : Set ℕ) := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα

  have hα_real : 0 < (α : ℝ) := by
    exact_mod_cast hα
  have hmul_ne_top :
      (expMeasure α) (Set.Ioi r) * poissonMeasure (α * d) ({l} : Set ℕ) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  -- Proof comment: upgrade the already-proved real-mass identity by comparing `toReal` on both
  -- finite sides of the measure equality.
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) hmul_ne_top, ENNReal.toReal_mul,
    ← measureReal_def, ← measureReal_def, ← measureReal_def]
  simpa using
    relativeBlockStrip_mass_eq_headGap_mass_mul_poissonSingleton
      (α := (α : ℝ)) hα_real l r hr d

/-- Under the finite product exponential law, the head-gap event depends
only on the zeroth coordinate and therefore has exactly the corresponding one-dimensional
exponential tail mass. -/
private theorem piExpMeasure_headGap_measure
    {α : NNReal} (hα : 0 < α) (l : ℕ) (r : ℝ) :
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α))
      {y : Fin (l + 1) → ℝ | r < y 0} =
      (expMeasure α) (Set.Ioi r) := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have hpre :
      {y : Fin (l + 1) → ℝ | r < y 0} = (Function.eval (0 : Fin (l + 1))) ⁻¹' Set.Ioi r := by
    ext y
    simp [Set.preimage]
  -- Proof comment: push the product law forward by evaluation at the zeroth coordinate and use
  -- the canonical marginal law of that coordinate.
  calc
    (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α))
        {y : Fin (l + 1) → ℝ | r < y 0}
      = Measure.map (Function.eval (0 : Fin (l + 1)))
          (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)) (Set.Ioi r) := by
            rw [hpre, Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi]
    _ = (expMeasure α) (Set.Ioi r) := by
          simpa using
            congrArg (fun ν : Measure ℝ ↦ ν (Set.Ioi r))
              ((measurePreserving_eval
                (fun _ : Fin (l + 1) ↦ expMeasure α)
                (0 : Fin (l + 1))).map_eq)

/-- Fixing the prefix coordinate turns the split head-gap event into the
corresponding one-dimensional head event in the tail block. -/
private theorem prodMk_preimage_prefixHeadEvent
    {K l : ℕ} (prefixBase : Set (Fin K → ℝ)) (r : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) :
    Prod.mk x ⁻¹'
        {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | p.1 ∈ prefixBase ∧ r p.1 < p.2 0} =
      {y : Fin (l + 1) → ℝ | x ∈ prefixBase ∧ r x < y 0} := by
  ext y
  -- Proof comment: fixing the prefix coordinate turns membership in the product head event into
  -- the same head-gap inequality with the fixed prefix datum `x`.
  simp

/-- Fixing the prefix coordinate turns the split strip event into the
corresponding residual relative strip in the tail block. -/
private theorem prodMk_preimage_prefixRelativeStrip
    {K l : ℕ} (d : NNReal) (prefixBase : Set (Fin K → ℝ))
    (r : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) :
    Prod.mk x ⁻¹'
        {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
          p.1 ∈ prefixBase ∧
            r p.1 < p.2 0 ∧
            (∑ i : Fin l, p.2 i.castSucc) ≤ r p.1 + d ∧
            r p.1 + d < ∑ i : Fin (l + 1), p.2 i} =
      {y : Fin (l + 1) → ℝ |
        x ∈ prefixBase ∧
          r x < y 0 ∧
          (∑ i : Fin l, y i.castSucc) ≤ r x + d ∧
          r x + d < ∑ i : Fin (l + 1), y i} := by
  ext y
  -- Proof comment: after fixing the prefix coordinate, the remaining fiber conditions are exactly
  -- the residual strip inequalities with the same prefix datum `x`.
  simp

/-- Pulling the split head-gap event back along a finite
split-block map rewrites it to the corresponding prefix/head predicate on `Ω`. -/
private theorem splitBlock_preimage_prefixHeadEvent
    {Ω : Type*} {K l : ℕ}
    (splitBlock : Ω → (Fin K → ℝ) × (Fin (l + 1) → ℝ))
    (prefixBase : Set (Fin K → ℝ)) (r : (Fin K → ℝ) → ℝ) :
    splitBlock ⁻¹'
        {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | p.1 ∈ prefixBase ∧ r p.1 < p.2 0} =
      {ω | (splitBlock ω).1 ∈ prefixBase ∧ r (splitBlock ω).1 < (splitBlock ω).2 0} := by
  ext ω
  -- Proof comment: the pulled-back head event is just the same conjunction evaluated on the two
  -- components of the split block at `ω`.
  simp

/-- Pulling the split relative-strip event back along a finite
split-block map rewrites it to the corresponding prefix/strip predicate on `Ω`. -/
private theorem splitBlock_preimage_prefixRelativeStrip
    {Ω : Type*} {K l : ℕ} (d : NNReal)
    (splitBlock : Ω → (Fin K → ℝ) × (Fin (l + 1) → ℝ))
    (prefixBase : Set (Fin K → ℝ)) (r : (Fin K → ℝ) → ℝ) :
    splitBlock ⁻¹'
        {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
          p.1 ∈ prefixBase ∧
            r p.1 < p.2 0 ∧
            (∑ i : Fin l, p.2 i.castSucc) ≤ r p.1 + d ∧
            r p.1 + d < ∑ i : Fin (l + 1), p.2 i} =
      {ω |
        (splitBlock ω).1 ∈ prefixBase ∧
          r (splitBlock ω).1 < (splitBlock ω).2 0 ∧
          (∑ i : Fin l, (splitBlock ω).2 i.castSucc) ≤ r (splitBlock ω).1 + d ∧
          r (splitBlock ω).1 + d < ∑ i : Fin (l + 1), (splitBlock ω).2 i} := by
  ext ω
  -- Proof comment: the pulled-back strip event is the same relative-strip conjunction written in
  -- terms of the split prefix block and tail block at `ω`.
  simp

/-- After fixing a measurable prefix base, the product exponential mass
of the residual relative-strip fibers factors through the matching head-gap event and the Poisson
singleton weight. -/
private theorem prefixBase_relativeStrip_prodMass_eq_mul_headGap
    {α : NNReal} (hα : 0 < α) {K l : ℕ} (d : NNReal)
    (prefixBase : Set (Fin K → ℝ)) (hprefixBase : MeasurableSet prefixBase)
    (r : (Fin K → ℝ) → ℝ) (hr_meas : Measurable r)
    (hr_nonneg : ∀ x ∈ prefixBase, 0 ≤ r x) :
    ((Measure.pi (fun _ : Fin K ↦ expMeasure α)).prod
      (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)))
      {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
        p.1 ∈ prefixBase ∧
          r p.1 < p.2 0 ∧
          (∑ i : Fin l, p.2 i.castSucc) ≤ r p.1 + d ∧
          r p.1 + d < ∑ i : Fin (l + 1), p.2 i} =
      (((Measure.pi (fun _ : Fin K ↦ expMeasure α)).prod
        (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)))
        {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
          p.1 ∈ prefixBase ∧ r p.1 < p.2 0}) *
        poissonMeasure (α * d) ({l} : Set ℕ) := by
  -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
  letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  let νPrefix : Measure (Fin K → ℝ) := Measure.pi (fun _ : Fin K ↦ expMeasure α)
  let νTail : Measure (Fin (l + 1) → ℝ) := Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)
  let stripEvent : Set ((Fin K → ℝ) × (Fin (l + 1) → ℝ)) :=
    {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
      p.1 ∈ prefixBase ∧
        r p.1 < p.2 0 ∧
        (∑ i : Fin l, p.2 i.castSucc) ≤ r p.1 + d ∧
        r p.1 + d < ∑ i : Fin (l + 1), p.2 i}
  let headEvent : Set ((Fin K → ℝ) × (Fin (l + 1) → ℝ)) :=
    {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | p.1 ∈ prefixBase ∧ r p.1 < p.2 0}
  let headMass : (Fin K → ℝ) → ENNReal := fun x ↦ νTail {y : Fin (l + 1) → ℝ | r x < y 0}
  let poissonMass : ENNReal := poissonMeasure (α * d) ({l} : Set ℕ)
  have hprefixMeas : MeasurableSet {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | p.1 ∈ prefixBase} := by
    simpa [Set.preimage] using hprefixBase.preimage measurable_fst
  have hheadCoord :
      Measurable (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦ p.2 0) :=
    (measurable_pi_apply 0).comp measurable_snd
  have htailSum :
      Measurable
        (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦ ∑ i : Fin l, p.2 i.castSucc) := by
    exact (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_pi_apply i.castSucc).comp measurable_snd)
  have htotalSum :
      Measurable
        (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦ ∑ i : Fin (l + 1), p.2 i) :=
    (prefixSum_measurable (l + 1)).comp measurable_snd
  have hresidual : Measurable (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦ r p.1 + d) :=
    (hr_meas.comp measurable_fst).add measurable_const
  have hheadMeas : MeasurableSet headEvent := by
    have hgap :
        MeasurableSet {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | r p.1 < p.2 0} := by
      have hdiff :
          Measurable (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦ p.2 0 - r p.1) :=
        hheadCoord.sub (hr_meas.comp measurable_fst)
      have hpre :
          {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | r p.1 < p.2 0} =
            (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦ p.2 0 - r p.1) ⁻¹' Set.Ioi 0 := by
        ext p
        simp [sub_pos]
      rw [hpre]
      exact hdiff measurableSet_Ioi
    -- Proof comment: the split head event is the intersection of the measurable prefix base and
    -- the measurable head-gap inequality.
    have hheadEq :
        headEvent =
          {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | p.1 ∈ prefixBase} ∩
            {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | r p.1 < p.2 0} := by
      ext p
      simp [headEvent, and_assoc]
    rw [hheadEq]
    exact hprefixMeas.inter hgap
  have hstripMeas : MeasurableSet stripEvent := by
    have hlower :
        MeasurableSet
          {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
            (∑ i : Fin l, p.2 i.castSucc) ≤ r p.1 + d} := by
      have hpre :
          {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
            (∑ i : Fin l, p.2 i.castSucc) ≤ r p.1 + d} =
            (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦
              (∑ i : Fin l, p.2 i.castSucc) - (r p.1 + d)) ⁻¹' Set.Iic 0 := by
        ext p
        simp
      rw [hpre]
      exact (htailSum.sub hresidual) measurableSet_Iic
    have hupper :
        MeasurableSet
          {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
            r p.1 + d < ∑ i : Fin (l + 1), p.2 i} := by
      have hpre :
          {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
            r p.1 + d < ∑ i : Fin (l + 1), p.2 i} =
            (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦
              (∑ i : Fin (l + 1), p.2 i) - (r p.1 + d)) ⁻¹' Set.Ioi 0 := by
        ext p
        simp [sub_pos]
      rw [hpre]
      exact (htotalSum.sub hresidual) measurableSet_Ioi
    -- Proof comment: the full strip event adds two measurable tail-sum inequalities to the head
    -- event.
    have hstripEq :
        stripEvent =
          (headEvent ∩
            {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
              (∑ i : Fin l, p.2 i.castSucc) ≤ r p.1 + d}) ∩
            {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
              r p.1 + d < ∑ i : Fin (l + 1), p.2 i} := by
      ext p
      simp [stripEvent, headEvent, and_assoc]
    rw [hstripEq]
    exact (hheadMeas.inter hlower).inter hupper
  have hheadSection :
      ∀ x : Fin K → ℝ, νTail (Prod.mk x ⁻¹' headEvent) = Set.indicator prefixBase headMass x := by
    intro x
    classical
    by_cases hx : x ∈ prefixBase
    · -- Proof comment: once the prefix coordinate lies in the base, the section is exactly the
      -- one-dimensional head-gap event in the tail block.
      rw [prodMk_preimage_prefixHeadEvent prefixBase r x]
      simp [headMass, Set.indicator_of_mem, hx]
    · -- Proof comment: outside the prefix base, the section is empty and the indicator vanishes.
      rw [prodMk_preimage_prefixHeadEvent prefixBase r x]
      simp [headMass, Set.indicator_of_notMem, hx]
  have hstripSection :
      ∀ x : Fin K → ℝ,
        νTail (Prod.mk x ⁻¹' stripEvent) = poissonMass * Set.indicator prefixBase headMass x := by
    intro x
    classical
    by_cases hx : x ∈ prefixBase
    · -- Proof comment: on the active prefix base, the closed relative-strip mass formula turns
      -- the whole tail section into the head-gap mass times the constant Poisson singleton.
      rw [prodMk_preimage_prefixRelativeStrip d prefixBase r x]
      simp [hx]
      rw [relativeBlockStrip_measure_eq_headGap_measure_mul_poissonSingleton
        hα l (r x) (hr_nonneg x hx) d]
      rw [← piExpMeasure_headGap_measure hα l (r x)]
      simpa [poissonMass, headMass, νTail, mul_comm]
    · -- Proof comment: outside the prefix base, the strip section is empty and therefore zero.
      rw [prodMk_preimage_prefixRelativeStrip d prefixBase r x]
      simp [poissonMass, headMass, Set.indicator_of_notMem, hx]
  have hpoisson_ne_top : poissonMass ≠ ⊤ := measure_ne_top _ _
  -- Proof comment: apply `Measure.prod_apply` once on each product event, rewrite both section
  -- masses pointwise, and pull the constant Poisson factor outside the outer integral.
  change (νPrefix.prod νTail) stripEvent = ((νPrefix.prod νTail) headEvent) * poissonMass
  rw [Measure.prod_apply hstripMeas, Measure.prod_apply hheadMeas]
  calc
    ∫⁻ x, νTail (Prod.mk x ⁻¹' stripEvent) ∂νPrefix
      = ∫⁻ x, poissonMass * Set.indicator prefixBase headMass x ∂νPrefix := by
          refine lintegral_congr_ae <| Filter.Eventually.of_forall hstripSection
    _ = poissonMass * ∫⁻ x, Set.indicator prefixBase headMass x ∂νPrefix := by
          simpa using
            (lintegral_const_mul'
              (μ := νPrefix) poissonMass (Set.indicator prefixBase headMass) hpoisson_ne_top)
    _ = (∫⁻ x, νTail (Prod.mk x ⁻¹' headEvent) ∂νPrefix) * poissonMass := by
          rw [mul_comm]
          congr 1
          refine lintegral_congr_ae <| Filter.Eventually.of_forall fun x ↦ ?_
          symm
          exact hheadSection x

omit [MeasurableSpace Ω] in
/-- On a genuine renewal path, fixing `N_s = K` and the increment over
`[s,t]` rewrites directly to the relative tail strip for the split block
`W K, ..., W (K + l)`. -/
private theorem renewal_increment_two_time_iff_splitRelativeBlockStrip
    (W : ℕ → Ω → ℝ) {ω : Ω}
    (h_arrival_strict : StrictMono (fun n ↦ arrivalTime W n ω))
    (h_arrival_tendsto : Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop)
    {s t : NNReal} (hst : s ≤ t) {K l : ℕ} :
    let r : ℝ := (s : ℝ) - arrivalTime W K ω
    arrivalTime W K ω ≤ s ∧
      (fun i : Fin (l + 1) ↦ W (K + i) ω) ∈
        {y : Fin (l + 1) → ℝ |
          r < y 0 ∧ (∑ i : Fin l, y i.castSucc) ≤ r + (t - s : NNReal) ∧
            r + (t - s : NNReal) < ∑ i : Fin (l + 1), y i} ↔
      (renewalProcess W s ω = K ∧
        renewalProcess W t ω - renewalProcess W s ω = l) := by
  dsimp
  have hthreshold :
      (s : ℝ) - arrivalTime W K ω + (t - s : NNReal) = (t : ℝ) - arrivalTime W K ω := by
    rw [NNReal.coe_sub hst]
    ring
  have hhead :
      (s : ℝ) - arrivalTime W K ω < W K ω ↔ s < arrivalTime W (K + 1) ω := by
    -- Proof comment: the residual-gap inequality is exactly the upper strip inequality at time
    -- `s` after rewriting `T_(K+1)` as `T_K + W_K`.
    constructor
    · intro h
      have hs : (s : ℝ) < arrivalTime W K ω + W K ω := by
        linarith
      simpa [arrivalTime_succ] using hs
    · intro h
      have hs : (s : ℝ) < arrivalTime W K ω + W K ω := by
        simpa [arrivalTime_succ] using h
      linarith
  have hprefixSum :
      (∑ i : Fin l, W (K + i) ω) =
        ∑ i ∈ Finset.range l, W (K + i) ω := by
    -- Proof comment: the `castSucc` block is the usual contiguous length-`l` tail block.
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ W (K + i) ω) l)
  have htotalSum :
      (∑ i : Fin (l + 1), W (K + i) ω) =
        ∑ i ∈ Finset.range (l + 1), W (K + i) ω := by
    -- Proof comment: the full `Fin (l + 1)` block sum is the standard `range (l + 1)` sum.
    simpa using (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ W (K + i) ω) (l + 1))
  constructor
  · rintro ⟨hKle, hmem⟩
    have hsplit :
        renewalProcess W s ω = K ∧
          renewalProcess W t ω - renewalProcess W s ω = l := by
      have hrel :
          arrivalTime W K ω ≤ s ∧
            s < arrivalTime W (K + 1) ω ∧
            (∑ i ∈ Finset.range l, W (K + i) ω) ≤ (t : ℝ) - arrivalTime W K ω ∧
            (t : ℝ) - arrivalTime W K ω < ∑ i ∈ Finset.range (l + 1), W (K + i) ω := by
        rcases hmem with ⟨hgap, hlower, hupper⟩
        refine ⟨hKle, hhead.mp ?_, ?_, ?_⟩
        · simpa using hgap
        · rw [hprefixSum] at hlower
          linarith [hlower, hthreshold]
        · rw [htotalSum] at hupper
          linarith [hupper, hthreshold]
      exact
        (renewalProcess_two_time_iff_relative_block_strip
          W h_arrival_strict h_arrival_tendsto hst).2 hrel
    exact hsplit
  · intro hcount
    have hrel :
        arrivalTime W K ω ≤ s ∧
          s < arrivalTime W (K + 1) ω ∧
          (∑ i ∈ Finset.range l, W (K + i) ω) ≤ (t : ℝ) - arrivalTime W K ω ∧
          (t : ℝ) - arrivalTime W K ω < ∑ i ∈ Finset.range (l + 1), W (K + i) ω :=
      (renewalProcess_two_time_iff_relative_block_strip
        W h_arrival_strict h_arrival_tendsto hst).1 hcount
    refine ⟨hrel.1, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · exact hhead.mpr hrel.2.1
    · rw [hprefixSum]
      linarith [hrel.2.2.1, hthreshold]
    · rw [htotalSum]
      linarith [hrel.2.2.2, hthreshold]

/-- The finite prefix-arrival map on `Fin K → ℝ` is measurable. -/
private theorem splitPrefixArrival_measurable
    {K : ℕ} (n : ℕ) :
    Measurable
      (fun x : Fin K → ℝ ↦
        Finset.sum (Finset.range n) fun i ↦ if hi : i < K then x ⟨i, hi⟩ else 0) := by
  -- Proof comment: each term is either the corresponding coordinate projection or the zero
  -- function, so the finite prefix sum is measurable.
  refine Finset.measurable_sum (Finset.range n) fun i _ ↦ ?_
  by_cases hi : i < K
  · let j : Fin K := ⟨i, hi⟩
    have hterm :
        (fun x : Fin K → ℝ ↦ if hi' : i < K then x ⟨i, hi'⟩ else 0) =
          fun x : Fin K → ℝ ↦ x j := by
      funext x
      simp [j, hi]
    rw [hterm]
    exact measurable_pi_apply j
  · simp [hi]

/-- Every truncated cumulative count of a finite increment label vector is
bounded by the total count of that vector. This is the arithmetic bridge needed to represent the
relevant arrival times using only the first `K` interarrivals in the split-block proof. -/
private theorem prefixRangeSum_le_total
    {m : ℕ} (k : Fin m → ℕ) (j : Fin m) :
    (∑ i ∈ Finset.range j.1, if hi : i < m then k ⟨i, hi⟩ else 0) ≤ ∑ i : Fin m, k i := by
  have hsum :
      (∑ i ∈ Finset.range j.1, if hi : i < m then k ⟨i, hi⟩ else 0) ≤
        ∑ i ∈ Finset.range m, if hi : i < m then k ⟨i, hi⟩ else 0 := by
    -- Proof comment: the prefix range is a subset of the full range, and every summand is a
    -- nonnegative natural number.
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_of_lt j.2))
      fun i _ _ ↦ Nat.zero_le _
  have htotal :
      (∑ i ∈ Finset.range m, if hi : i < m then k ⟨i, hi⟩ else 0) = ∑ i : Fin m, k i := by
    simpa using
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if hi : i < m then k ⟨i, hi⟩ else 0) m).symm
  rw [htotal] at hsum
  exact hsum

omit [MeasurableSpace Ω] in
/-- Evaluating the finite split-prefix sum on the concrete prefix
block `(W 0, ..., W (K - 1))` recovers the arrival time `T_n` whenever `n ≤ K`. -/
private theorem splitPrefixArrival_eval_eq_arrivalTime
    (W : ℕ → Ω → ℝ) {K n : ℕ} (ω : Ω) (hn : n ≤ K) :
    (∑ i ∈ Finset.range n, if hi : i < K then (fun j : Fin K ↦ W j ω) ⟨i, hi⟩ else 0) =
      arrivalTime W n ω := by
  -- Proof comment: under the bound `n ≤ K`, every index in `range n` lands in the stored prefix
  -- block, so the truncated prefix sum is exactly the usual arrival-time sum.
  have hEq :
      (∑ i ∈ Finset.range n, if hi : i < K then W i ω else 0) =
        ∑ i ∈ Finset.range n, W i ω := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hiK : i < K := lt_of_lt_of_le (Finset.mem_range.mp hi) hn
    simp [hiK]
  simpa [arrivalTime] using hEq

/-- The zero-anchored increment-vector singleton masses are exactly the
singleton masses of the corresponding product Poisson law. -/
private theorem zeroAnchoredRenewalIncrementFinGrid_singletonMassOfIidExponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α)
    {m : ℕ} (u : Fin (m + 1) → NNReal) (hu0 : u 0 = 0) (hu : Monotone u)
    (k : Fin m → ℕ) :
    μ
      ({ω |
          (fun i : Fin m ↦
            renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω) = k})
      =
        (Measure.pi (fun i : Fin m ↦ poissonMeasure (α * (u i.succ - u i.castSucc))))
          ({k} : Set (Fin m → ℕ)) := by
  classical
  induction m with
  | zero =>
      -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
      letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
      -- Local instance justification (proof-local temporary data): The interarrival law transports the positive-rate exponential probability measure to μ; probability-space integration and singleton-mass inference require this derived evidence.
      letI : IsProbabilityMeasure μ := hW0_law.isProbabilityMeasure
      -- Proof comment: for the empty grid there is only one increment vector, so both singleton
      -- events are the whole space.
      have hleft :
          ({ω |
              (fun i : Fin 0 ↦
                renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω) =
                  k} : Set Ω) = Set.univ := by
        ext ω
        constructor
        · intro _
          simp
        · intro _
          funext i
          exact Fin.elim0 i
      have hright : ({k} : Set (Fin 0 → ℕ)) = Set.univ := by
        ext x
        constructor
        · intro _
          simp
        · intro _
          funext i
          exact Fin.elim0 i
      calc
        μ
            ({ω |
                (fun i : Fin 0 ↦
                  renewalProcess W (u i.succ) ω -
                    renewalProcess W (u i.castSucc) ω) = k})
            = μ Set.univ := by rw [hleft]
        _ = 1 := measure_univ
        _ = (Measure.pi (fun i : Fin 0 ↦ poissonMeasure (α * (u i.succ - u i.castSucc))))
              ({k} : Set (Fin 0 → ℕ)) := by
              rw [hright]
              simp
  | succ m ih =>
      let uPrefix : Fin (m + 1) → NNReal := fun j ↦ u j.castSucc
      let kPrefix : Fin m → ℕ := fun i ↦ k i.castSucc
      let s : NNReal := u (Fin.castSucc (Fin.last m))
      let t : NNReal := u (Fin.last (m + 1))
      let K : ℕ := ∑ i : Fin m, k i.castSucc
      have huPrefix0 : uPrefix 0 = 0 := by
        -- Proof comment: removing the terminal grid point preserves the zero anchor.
        simpa [uPrefix] using hu0
      have huPrefix : Monotone uPrefix := by
        -- Proof comment: the prefix grid is the original grid precomposed with `Fin.castSucc`.
        intro a b hab
        exact hu (show a.castSucc ≤ b.castSucc by simpa using hab)
      have hPrefixMass :
          μ
            ({ω |
                (fun i : Fin m ↦
                  renewalProcess W (uPrefix i.succ) ω -
                    renewalProcess W (uPrefix i.castSucc) ω) = kPrefix})
            =
              (Measure.pi
                (fun i : Fin m ↦
                  poissonMeasure (α * (uPrefix i.succ - uPrefix i.castSucc))))
                ({kPrefix} : Set (Fin m → ℕ)) :=
        ih uPrefix huPrefix0 huPrefix kPrefix
      have hEventSplit :
          ({ω |
              (fun i : Fin (m + 1) ↦
                renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω) =
                  k} : Set Ω)
            =
              {ω |
                (fun i : Fin m ↦
                  renewalProcess W (uPrefix i.succ) ω -
                    renewalProcess W (uPrefix i.castSucc) ω) = kPrefix ∧
                  renewalProcess W t ω - renewalProcess W s ω =
                    k (Fin.last m)} := by
        ext ω
        constructor
        · intro hω
          refine ⟨?_, ?_⟩
          · funext i
            simpa [uPrefix, kPrefix] using congrFun hω i.castSucc
          · simpa [s, t] using congrFun hω (Fin.last m)
        · rintro ⟨hprefix, hlast⟩
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simpa [s, t] using hlast
          · intro j
            simpa [uPrefix, kPrefix] using congrFun hprefix j
      have hEventWithCount :
          ({ω |
              (fun i : Fin m ↦
                renewalProcess W (uPrefix i.succ) ω -
                  renewalProcess W (uPrefix i.castSucc) ω) = kPrefix ∧
                renewalProcess W t ω - renewalProcess W s ω =
                  k (Fin.last m)} : Set Ω)
            =
              {ω |
                (fun i : Fin m ↦
                  renewalProcess W (uPrefix i.succ) ω -
                    renewalProcess W (uPrefix i.castSucc) ω) = kPrefix ∧
                renewalProcess W s ω = K ∧
                  renewalProcess W t ω - renewalProcess W s ω =
                    k (Fin.last m)} := by
        ext ω
        constructor
        · rintro ⟨hprefix, hlast⟩
          have hinc :
              ∀ i : Fin (m + 1),
                renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω =
                  k i := by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · simpa [s, t] using hlast
            · intro j
              simpa [uPrefix, kPrefix] using congrFun hprefix j
          refine ⟨hprefix, ?_, hlast⟩
          -- Proof comment: the prefix increment event fixes the penultimate count to the
          -- cumulative prefix sum `K`.
          simpa [K] using
            renewalProcess_finGrid_penultimate_count
              W (ω := ω) (u := u) hu0 hu k hinc
        · rintro ⟨hprefix, _, hlast⟩
          exact ⟨hprefix, hlast⟩
      have hPoissonSplit :
          (Measure.pi (fun i : Fin (m + 1) ↦ poissonMeasure (α * (u i.succ - u i.castSucc))))
            ({k} : Set (Fin (m + 1) → ℕ))
            =
              (Measure.pi
                (fun i : Fin m ↦
                  poissonMeasure (α * (uPrefix i.succ - uPrefix i.castSucc))))
                ({kPrefix} : Set (Fin m → ℕ)) *
                poissonMeasure (α * (t - s)) ({k (Fin.last m)} : Set ℕ) := by
        -- Proof comment: split the product singleton mass into the prefix coordinates and the last
        -- coordinate once, using the canonical `Fin` product decomposition.
        rw [Measure.pi_singleton, Measure.pi_singleton, Fin.prod_univ_castSucc]
        simp [uPrefix, kPrefix, s, t]
      have hMassFactor :
          μ
            ({ω |
                (fun i : Fin m ↦
                  renewalProcess W (uPrefix i.succ) ω -
                    renewalProcess W (uPrefix i.castSucc) ω) = kPrefix ∧
                renewalProcess W s ω = K ∧
                  renewalProcess W t ω - renewalProcess W s ω =
                    k (Fin.last m)})
            =
              μ
                ({ω |
                    (fun i : Fin m ↦
                      renewalProcess W (uPrefix i.succ) ω -
                        renewalProcess W (uPrefix i.castSucc) ω) = kPrefix}) *
                poissonMeasure (α * (t - s)) ({k (Fin.last m)} : Set ℕ) := by
        let l : ℕ := k (Fin.last m)
        let prefixEvent : Set Ω :=
          {ω |
            (fun i : Fin m ↦
              renewalProcess W (uPrefix i.succ) ω -
                renewalProcess W (uPrefix i.castSucc) ω) = kPrefix}
        let fullEvent : Set Ω :=
          {ω |
            (fun i : Fin m ↦
              renewalProcess W (uPrefix i.succ) ω -
                renewalProcess W (uPrefix i.castSucc) ω) = kPrefix ∧
            renewalProcess W s ω = K ∧
              renewalProcess W t ω - renewalProcess W s ω = l}
        let splitBlock : Ω → (Fin K → ℝ) × (Fin (l + 1) → ℝ) :=
          fun ω ↦ ((fun i : Fin K ↦ W i ω), fun i : Fin (l + 1) ↦ W (K + i) ω)
        let prefixCount : Fin (m + 1) → ℕ :=
          fun j ↦ ∑ i ∈ Finset.range j.1, if hi : i < m then kPrefix ⟨i, hi⟩ else 0
        let prefixArrival : ℕ → (Fin K → ℝ) → ℝ :=
          fun n x ↦ ∑ i ∈ Finset.range n, if hi : i < K then x ⟨i, hi⟩ else 0
        let residualGap : (Fin K → ℝ) → ℝ :=
          fun x ↦ (s : ℝ) - prefixArrival K x
        let prefixBase : Set (Fin K → ℝ) :=
          {x |
            ∀ j : Fin (m + 1),
              prefixArrival (prefixCount j) x ≤ uPrefix j ∧
                if hlt : prefixCount j < K then
                  uPrefix j < prefixArrival (prefixCount j + 1) x
                else
                  True}
        let headEvent : Set ((Fin K → ℝ) × (Fin (l + 1) → ℝ)) :=
          {p | p.1 ∈ prefixBase ∧ residualGap p.1 < p.2 0}
        let stripEvent : Set ((Fin K → ℝ) × (Fin (l + 1) → ℝ)) :=
          {p |
            p.1 ∈ prefixBase ∧
              residualGap p.1 < p.2 0 ∧
              (∑ i : Fin l, p.2 i.castSucc) ≤ residualGap p.1 + ((t - s : NNReal) : ℝ) ∧
              residualGap p.1 + ((t - s : NNReal) : ℝ) < ∑ i : Fin (l + 1), p.2 i}
        let ν : Measure ((Fin K → ℝ) × (Fin (l + 1) → ℝ)) :=
          ((Measure.pi (fun _ : Fin K ↦ expMeasure α)).prod
            (Measure.pi (fun _ : Fin (l + 1) ↦ expMeasure α)))
        -- Local instance justification (proof-local temporary data): The explicit positive rate supplies the exponential probability measure needed by product-measure, marginal-law and integrability inference in this proof.
        letI : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
        -- Local instance justification (proof-local temporary data): The interarrival law transports the positive-rate exponential probability measure to μ; probability-space integration and singleton-mass inference require this derived evidence.
        letI : IsProbabilityMeasure μ := hW0_law.isProbabilityMeasure
        have hst : s ≤ t := by
          change u (Fin.castSucc (Fin.last m)) ≤ u (Fin.last (m + 1))
          exact hu (by simp [Fin.le_iff_val_le_val])
        have hprefixCount_last : prefixCount (Fin.last m) = K := by
          simpa [prefixCount, K, kPrefix] using
            (Fin.sum_univ_eq_sum_range
              (fun i : ℕ ↦ if hi : i < m then kPrefix ⟨i, hi⟩ else 0) m).symm
        have hprefixCount_le : ∀ j : Fin (m + 1), prefixCount j ≤ K := by
          intro j
          refine Fin.lastCases ?_ ?_ j
          · simpa [hprefixCount_last]
          · intro i
            simpa [prefixCount, K, kPrefix] using prefixRangeSum_le_total kPrefix i
        have huPrefix_le_s : ∀ j : Fin (m + 1), uPrefix j ≤ s := by
          intro j
          change u j.castSucc ≤ u (Fin.castSucc (Fin.last m))
          exact hu <| Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ j.2)
        have hprefixArrival_meas : ∀ n : ℕ, Measurable (prefixArrival n) := by
          intro n
          simpa [prefixArrival] using splitPrefixArrival_measurable (K := K) n
        have hprefixArrival_eval :
            ∀ {ω : Ω} {n : ℕ}, n ≤ K →
              prefixArrival n ((splitBlock ω).1) = arrivalTime W n ω := by
          intro ω n hn
          simpa [splitBlock, prefixArrival] using
            splitPrefixArrival_eval_eq_arrivalTime W (K := K) (n := n) ω hn
        have hheadGap_iff :
            ∀ {ω : Ω},
              residualGap ((splitBlock ω).1) < (splitBlock ω).2 0 ↔
                s < arrivalTime W (K + 1) ω := by
          intro ω
          have hprefixK : prefixArrival K ((splitBlock ω).1) = arrivalTime W K ω :=
            hprefixArrival_eval (ω := ω) (n := K) le_rfl
          have hresidual :
              residualGap ((splitBlock ω).1) = (s : ℝ) - arrivalTime W K ω := by
            simpa [residualGap] using congrArg (fun z ↦ (s : ℝ) - z) hprefixK
          have htail0 : (splitBlock ω).2 0 = W K ω := by
            simp [splitBlock]
          constructor
          · intro hgap
            rw [hresidual, htail0] at hgap
            have hs' : (s : ℝ) < arrivalTime W K ω + W K ω := by
              linarith
            simpa [arrivalTime_succ] using hs'
          · intro hsUpper
            have hs' : (s : ℝ) < arrivalTime W K ω + W K ω := by
              simpa [arrivalTime_succ] using hsUpper
            rw [hresidual, htail0]
            linarith

        have hprefixPathwise :
            ∀ {ω : Ω},
              StrictMono (fun n ↦ arrivalTime W n ω) →
              Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop →
              (ω ∈ prefixEvent ↔ splitBlock ω ∈ headEvent) := by
          intro ω hstrict htend
          have hstrips :
              (∀ i : Fin m,
                  renewalProcess W (uPrefix i.succ) ω -
                    renewalProcess W (uPrefix i.castSucc) ω = kPrefix i) ↔
                ∀ j : Fin (m + 1),
                  arrivalTime W (prefixCount j) ω ≤ uPrefix j ∧
                    uPrefix j < arrivalTime W (prefixCount j + 1) ω := by
            simpa [prefixCount] using
              (renewalProcess_finGrid_iff_arrival_strips
                W hstrict htend huPrefix0 huPrefix kPrefix)
          constructor
          · intro hω
            have hinc :
                ∀ i : Fin m,
                  renewalProcess W (uPrefix i.succ) ω -
                    renewalProcess W (uPrefix i.castSucc) ω = kPrefix i := by
              intro i
              simpa using congrFun hω i
            have hstrip := hstrips.1 hinc
            refine ⟨?_, ?_⟩
            · change
                ∀ j : Fin (m + 1),
                  prefixArrival (prefixCount j) ((splitBlock ω).1) ≤ uPrefix j ∧
                    if hlt : prefixCount j < K then
                      uPrefix j < prefixArrival (prefixCount j + 1) ((splitBlock ω).1)
                    else
                      True
              intro j
              refine ⟨?_, ?_⟩
              · rw [hprefixArrival_eval (ω := ω) (n := prefixCount j) (hprefixCount_le j)]
                exact (hstrip j).1
              · by_cases hlt : prefixCount j < K
                · have hupper :
                      uPrefix j < prefixArrival (prefixCount j + 1) ((splitBlock ω).1) := by
                    rw [hprefixArrival_eval (ω := ω) (n := prefixCount j + 1)
                      (Nat.succ_le_of_lt hlt)]
                    exact (hstrip j).2
                  simpa [hlt] using hupper
                · simp [hlt]
            · have hsUpper : s < arrivalTime W (K + 1) ω := by
                simpa [uPrefix, s, hprefixCount_last] using (hstrip (Fin.last m)).2
              exact (hheadGap_iff (ω := ω)).2 hsUpper
          · intro hω
            have hω' :
                (splitBlock ω).1 ∈ prefixBase ∧
                  residualGap ((splitBlock ω).1) < (splitBlock ω).2 0 := by
              simpa [headEvent] using hω
            rcases hω' with ⟨hbase, hgap⟩
            have hbase' :
                ∀ j : Fin (m + 1),
                  prefixArrival (prefixCount j) ((splitBlock ω).1) ≤ uPrefix j ∧
                    if hlt : prefixCount j < K then
                      uPrefix j < prefixArrival (prefixCount j + 1) ((splitBlock ω).1)
                    else
                      True := by
              simpa [prefixBase] using hbase
            have hsUpper : s < arrivalTime W (K + 1) ω := (hheadGap_iff (ω := ω)).1 hgap
            have hstrip :
                ∀ j : Fin (m + 1),
                  arrivalTime W (prefixCount j) ω ≤ uPrefix j ∧
                    uPrefix j < arrivalTime W (prefixCount j + 1) ω := by
              intro j
              have hj := hbase' j
              refine ⟨?_, ?_⟩
              · rw [← hprefixArrival_eval (ω := ω) (n := prefixCount j) (hprefixCount_le j)]
                exact hj.1
              · by_cases hlt : prefixCount j < K
                · have hupper :
                      uPrefix j < prefixArrival (prefixCount j + 1) ((splitBlock ω).1) := by
                    simpa [hlt] using hj.2
                  rw [hprefixArrival_eval (ω := ω) (n := prefixCount j + 1)
                    (Nat.succ_le_of_lt hlt)] at hupper
                  exact hupper
                · have hEqK : prefixCount j = K :=
                    (Nat.lt_or_eq_of_le (hprefixCount_le j)).resolve_left hlt
                  have huj : (uPrefix j : ℝ) ≤ s := huPrefix_le_s j
                  simpa [hEqK] using lt_of_le_of_lt huj hsUpper
            have hinc := hstrips.2 hstrip
            funext i
            exact hinc i
        have hfullPathwise :
            ∀ {ω : Ω},
              StrictMono (fun n ↦ arrivalTime W n ω) →
              Tendsto (fun n ↦ arrivalTime W n ω) atTop atTop →
              (ω ∈ fullEvent ↔ splitBlock ω ∈ stripEvent) := by
          intro ω hstrict htend
          have hprefix := hprefixPathwise (ω := ω) hstrict htend
          constructor
          · intro hω
            rcases hω with ⟨hprefixEvent, hsCount, hlastCount⟩
            have hhead : splitBlock ω ∈ headEvent := hprefix.1 hprefixEvent
            have hhead' :
                (splitBlock ω).1 ∈ prefixBase ∧
                  residualGap ((splitBlock ω).1) < (splitBlock ω).2 0 := by
              simpa [headEvent] using hhead
            rcases hhead' with ⟨hbase, _⟩
            have hresidual :
                residualGap ((splitBlock ω).1) = (s : ℝ) - arrivalTime W K ω := by
              simpa [residualGap] using
                congrArg (fun z ↦ (s : ℝ) - z)
                  (hprefixArrival_eval (ω := ω) (n := K) le_rfl)
            have hrelRaw :=
              (renewal_increment_two_time_iff_splitRelativeBlockStrip
                W hstrict htend hst (K := K) (l := l)).2
                ⟨hsCount, by simpa [l] using hlastCount⟩
            rcases hrelRaw with ⟨_, htailRaw⟩
            rcases htailRaw with ⟨hgapRaw, hlowerRaw, hupperRaw⟩
            have hgap :
                residualGap ((splitBlock ω).1) < (splitBlock ω).2 0 := by
              simpa [splitBlock, hresidual] using hgapRaw
            have hlower :
                (∑ i : Fin l, (splitBlock ω).2 i.castSucc) ≤
                  residualGap ((splitBlock ω).1) + ((t - s : NNReal) : ℝ) := by
              simpa [splitBlock, hresidual] using hlowerRaw
            have hupper :
                residualGap ((splitBlock ω).1) + ((t - s : NNReal) : ℝ) <
                  ∑ i : Fin (l + 1), (splitBlock ω).2 i := by
              simpa [splitBlock, hresidual] using hupperRaw
            simpa [stripEvent] using ⟨hbase, hgap, hlower, hupper⟩
          · intro hω
            have hω' :
                (splitBlock ω).1 ∈ prefixBase ∧
                  residualGap ((splitBlock ω).1) < (splitBlock ω).2 0 ∧
                    (∑ i : Fin l, (splitBlock ω).2 i.castSucc) ≤
                      residualGap ((splitBlock ω).1) + ((t - s : NNReal) : ℝ) ∧
                    residualGap ((splitBlock ω).1) + ((t - s : NNReal) : ℝ) <
                      ∑ i : Fin (l + 1), (splitBlock ω).2 i := by
              simpa [stripEvent] using hω
            rcases hω' with ⟨hbase, hgap, hlower, hupper⟩
            have hprefixEvent : ω ∈ prefixEvent := by
              exact hprefix.2 (by simpa [headEvent] using ⟨hbase, hgap⟩)
            have hinc :
                ∀ i : Fin m,
                  renewalProcess W (uPrefix i.succ) ω -
                    renewalProcess W (uPrefix i.castSucc) ω = kPrefix i := by
              intro i
              simpa using congrFun hprefixEvent i
            have hprefixStrips :
                ∀ j : Fin (m + 1),
                  arrivalTime W (prefixCount j) ω ≤ uPrefix j ∧
                    uPrefix j < arrivalTime W (prefixCount j + 1) ω := by
              simpa [prefixCount] using
                (renewalProcess_finGrid_iff_arrival_strips
                  W hstrict htend huPrefix0 huPrefix kPrefix).1 hinc
            have hKle : arrivalTime W K ω ≤ s := by
              simpa [uPrefix, s, hprefixCount_last] using (hprefixStrips (Fin.last m)).1
            have hresidual :
                residualGap ((splitBlock ω).1) = (s : ℝ) - arrivalTime W K ω := by
              simpa [residualGap] using
                congrArg (fun z ↦ (s : ℝ) - z)
                  (hprefixArrival_eval (ω := ω) (n := K) le_rfl)
            have hgapRaw : (s : ℝ) - arrivalTime W K ω < W K ω := by
              simpa [splitBlock, hresidual] using hgap
            have hlowerRaw := by
              simpa [splitBlock, hresidual] using hlower
            have hupperRaw := by
              simpa [splitBlock, hresidual] using hupper
            have hcounts :
                renewalProcess W s ω = K ∧
                  renewalProcess W t ω - renewalProcess W s ω = l := by
              simpa [l] using
                (renewal_increment_two_time_iff_splitRelativeBlockStrip
                  W hstrict htend hst (K := K) (l := l)).1
                  ⟨hKle, by simpa using ⟨hgapRaw, hlowerRaw, hupperRaw⟩⟩
            exact ⟨hprefixEvent, hcounts.1, hcounts.2⟩
        have hlowerSet :
            ∀ j : Fin (m + 1),
              MeasurableSet {x : Fin K → ℝ | prefixArrival (prefixCount j) x ≤ uPrefix j} := by
          intro j
          have hpre :
              {x : Fin K → ℝ | prefixArrival (prefixCount j) x ≤ uPrefix j} =
                (fun x : Fin K → ℝ ↦ prefixArrival (prefixCount j) x - uPrefix j) ⁻¹' Set.Iic 0 := by
            ext x
            simp
          rw [hpre]
          exact ((hprefixArrival_meas (prefixCount j)).sub measurable_const) measurableSet_Iic
        have hupperSet :
            ∀ j : Fin (m + 1),
              MeasurableSet
                {x : Fin K → ℝ | uPrefix j < prefixArrival (prefixCount j + 1) x} := by
          intro j
          have hpre :
              {x : Fin K → ℝ | uPrefix j < prefixArrival (prefixCount j + 1) x} =
                (fun x : Fin K → ℝ ↦ prefixArrival (prefixCount j + 1) x - uPrefix j) ⁻¹' Set.Ioi 0 := by
            ext x
            simp [sub_pos]
          rw [hpre]
          exact
            ((hprefixArrival_meas (prefixCount j + 1)).sub measurable_const) measurableSet_Ioi
        have hprefixBase_eq :
            prefixBase =
              ⋂ j : Fin (m + 1),
                ({x : Fin K → ℝ | prefixArrival (prefixCount j) x ≤ uPrefix j} ∩
                  if hlt : prefixCount j < K then
                    {x : Fin K → ℝ | uPrefix j < prefixArrival (prefixCount j + 1) x}
                  else
                    Set.univ) := by
          ext x
          simp [prefixBase]
        have hprefixBase : MeasurableSet prefixBase := by
          rw [hprefixBase_eq]
          refine MeasurableSet.iInter ?_
          intro j
          refine (hlowerSet j).inter ?_
          by_cases hlt : prefixCount j < K
          · simpa [hlt] using hupperSet j
          · simpa [hlt] using (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Fin K → ℝ)))
        have hresidual_meas : Measurable residualGap := by
          simpa only [residualGap, Function.comp_def] using
            (measurable_const_sub (s : ℝ)).comp (hprefixArrival_meas K)
        have hresidual_nonneg : ∀ x ∈ prefixBase, 0 ≤ residualGap x := by
          intro x hx
          have hx' :
              ∀ j : Fin (m + 1),
                prefixArrival (prefixCount j) x ≤ uPrefix j ∧
                  if hlt : prefixCount j < K then
                    uPrefix j < prefixArrival (prefixCount j + 1) x
                  else
                    True := by
            simpa [prefixBase] using hx
          have hKle_x : prefixArrival K x ≤ s := by
            simpa [uPrefix, s, hprefixCount_last] using (hx' (Fin.last m)).1
          have hresid : residualGap x = (s : ℝ) - prefixArrival K x := by
            rfl
          rw [hresid]
          linarith
        have hheadEvent : MeasurableSet headEvent := by
          have hprefixMeas :
              MeasurableSet {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | p.1 ∈ prefixBase} := by
            simpa [Set.preimage] using hprefixBase.preimage measurable_fst
          have hgapMeas :
              MeasurableSet
                {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | residualGap p.1 < p.2 0} := by
            have hpre :
                {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | residualGap p.1 < p.2 0} =
                  (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦ p.2 0 - residualGap p.1) ⁻¹' Set.Ioi 0 := by
              ext p
              simp [sub_pos]
            rw [hpre]
            exact
              (((measurable_pi_apply 0).comp measurable_snd).sub
                (hresidual_meas.comp measurable_fst)) measurableSet_Ioi
          have hEq :
              headEvent =
                {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | p.1 ∈ prefixBase} ∩
                  {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) | residualGap p.1 < p.2 0} := by
            ext p
            simp [headEvent, and_assoc]
          rw [hEq]
          exact hprefixMeas.inter hgapMeas
        have hstripEvent : MeasurableSet stripEvent := by
          have hlower :
              MeasurableSet
                {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
                  (∑ i : Fin l, p.2 i.castSucc) ≤ residualGap p.1 + ((t - s : NNReal) : ℝ)} := by
            have hpre :
                {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
                  (∑ i : Fin l, p.2 i.castSucc) ≤ residualGap p.1 + ((t - s : NNReal) : ℝ)} =
                  (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦
                    (∑ i : Fin l, p.2 i.castSucc) -
                      (residualGap p.1 + ((t - s : NNReal) : ℝ))) ⁻¹' Set.Iic 0 := by
              ext p
              simp
            rw [hpre]
            exact
              (((Finset.measurable_sum Finset.univ fun i _ ↦
                  (measurable_pi_apply i.castSucc).comp measurable_snd).sub
                ((hresidual_meas.comp measurable_fst).add measurable_const)) measurableSet_Iic)
          have hupper :
              MeasurableSet
                {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
                  residualGap p.1 + ((t - s : NNReal) : ℝ) < ∑ i : Fin (l + 1), p.2 i} := by
            have hpre :
                {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
                  residualGap p.1 + ((t - s : NNReal) : ℝ) < ∑ i : Fin (l + 1), p.2 i} =
                  (fun p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) ↦
                    (∑ i : Fin (l + 1), p.2 i) -
                      (residualGap p.1 + ((t - s : NNReal) : ℝ))) ⁻¹' Set.Ioi 0 := by
              ext p
              simp [sub_pos]
            rw [hpre]
            exact
              (((prefixSum_measurable (l + 1)).comp measurable_snd).sub
                ((hresidual_meas.comp measurable_fst).add measurable_const)) measurableSet_Ioi
          have hEq :
              stripEvent =
                (headEvent ∩
                  {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
                    (∑ i : Fin l, p.2 i.castSucc) ≤
                      residualGap p.1 + ((t - s : NNReal) : ℝ)}) ∩
                  {p : (Fin K → ℝ) × (Fin (l + 1) → ℝ) |
                    residualGap p.1 + ((t - s : NNReal) : ℝ) <
                      ∑ i : Fin (l + 1), p.2 i} := by
            ext p
            simp [stripEvent, headEvent, and_assoc]
          rw [hEq]
          exact (hheadEvent.inter hlower).inter hupper
        have hprefixEvent_ae : prefixEvent =ᵐ[μ] splitBlock ⁻¹' headEvent := by
          filter_upwards
            [ae_arrivalTime_strictMono_and_tendsto_of_iid_exponential
              μ α W hW_iid hW0_law hα] with ω hgood
          change (ω ∈ prefixEvent) = (splitBlock ω ∈ headEvent)
          exact propext (hprefixPathwise (ω := ω) hgood.1 hgood.2)
        have hfullEvent_ae : fullEvent =ᵐ[μ] splitBlock ⁻¹' stripEvent := by
          filter_upwards
            [ae_arrivalTime_strictMono_and_tendsto_of_iid_exponential
              μ α W hW_iid hW0_law hα] with ω hgood
          change (ω ∈ fullEvent) = (splitBlock ω ∈ stripEvent)
          exact propext (hfullPathwise (ω := ω) hgood.1 hgood.2)
        have hsplitLaw : HasLaw splitBlock ν μ := by
          simpa [splitBlock, ν] using
            prefixBlockPairHasLawOfIidExponential μ α W hW_iid hW0_law hα K l
        have hmap_head : μ (splitBlock ⁻¹' headEvent) = ν headEvent := by
          calc
            μ (splitBlock ⁻¹' headEvent) = Measure.map splitBlock μ headEvent := by
              symm
              exact Measure.map_apply_of_aemeasurable hsplitLaw.aemeasurable hheadEvent
            _ = ν headEvent := by
              rw [hsplitLaw.map_eq]
        have hmap_strip : μ (splitBlock ⁻¹' stripEvent) = ν stripEvent := by
          calc
            μ (splitBlock ⁻¹' stripEvent) = Measure.map splitBlock μ stripEvent := by
              symm
              exact Measure.map_apply_of_aemeasurable hsplitLaw.aemeasurable hstripEvent
            _ = ν stripEvent := by
              rw [hsplitLaw.map_eq]
        have hfactor :
            ν stripEvent = ν headEvent * poissonMeasure (α * (t - s)) ({l} : Set ℕ) := by
          simpa [ν, stripEvent, headEvent] using
            prefixBase_relativeStrip_prodMass_eq_mul_headGap
              (α := α) hα (K := K) (l := l) (d := t - s)
              prefixBase hprefixBase residualGap hresidual_meas hresidual_nonneg
        have hmass :
            μ fullEvent = μ prefixEvent * poissonMeasure (α * (t - s)) ({l} : Set ℕ) := by
          calc
            μ fullEvent = μ (splitBlock ⁻¹' stripEvent) := hfullEvent_ae.measure_eq
            _ = ν stripEvent := hmap_strip
            _ = ν headEvent * poissonMeasure (α * (t - s)) ({l} : Set ℕ) := hfactor
            _ = μ (splitBlock ⁻¹' headEvent) * poissonMeasure (α * (t - s)) ({l} : Set ℕ) := by
                  rw [← hmap_head]
            _ = μ prefixEvent * poissonMeasure (α * (t - s)) ({l} : Set ℕ) := by
                  rw [← hprefixEvent_ae.measure_eq]
        simpa [fullEvent, prefixEvent, l] using hmass
      calc
        μ
            ({ω |
                (fun i : Fin (m + 1) ↦
                  renewalProcess W (u i.succ) ω -
                    renewalProcess W (u i.castSucc) ω) = k})
            =
              μ
                ({ω |
                    (fun i : Fin m ↦
                      renewalProcess W (uPrefix i.succ) ω -
                        renewalProcess W (uPrefix i.castSucc) ω) = kPrefix ∧
                    renewalProcess W t ω - renewalProcess W s ω =
                      k (Fin.last m)}) := by
                rw [hEventSplit]
        _ =
            μ
              ({ω |
                  (fun i : Fin m ↦
                    renewalProcess W (uPrefix i.succ) ω -
                      renewalProcess W (uPrefix i.castSucc) ω) = kPrefix ∧
                  renewalProcess W s ω = K ∧
                    renewalProcess W t ω - renewalProcess W s ω =
                      k (Fin.last m)}) := by
                rw [hEventWithCount]
        _ =
            μ
              ({ω |
                  (fun i : Fin m ↦
                    renewalProcess W (uPrefix i.succ) ω -
                      renewalProcess W (uPrefix i.castSucc) ω) = kPrefix}) *
              poissonMeasure (α * (t - s)) ({k (Fin.last m)} : Set ℕ) := hMassFactor
        _ =
            (Measure.pi
              (fun i : Fin m ↦ poissonMeasure (α * (uPrefix i.succ - uPrefix i.castSucc))))
              ({kPrefix} : Set (Fin m → ℕ)) *
              poissonMeasure (α * (t - s)) ({k (Fin.last m)} : Set ℕ) := by
                rw [hPrefixMass]
        _ =
            (Measure.pi (fun i : Fin (m + 1) ↦ poissonMeasure (α * (u i.succ - u i.castSucc))))
              ({k} : Set (Fin (m + 1) → ℕ)) := by
                rw [hPoissonSplit]

/-- On a zero-anchored monotone grid, the whole increment vector has the
product Poisson law determined by the grid spacings. -/
private theorem zeroAnchoredRenewalIncrementFinGridHasLawPiPoissonOfIidExponential
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α)
    {m : ℕ} (u : Fin (m + 1) → NNReal) (hu0 : u 0 = 0) (hu : Monotone u) :
    HasLaw
      (fun ω ↦ fun i : Fin m ↦
        renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω)
      (Measure.pi (fun i : Fin m ↦ poissonMeasure (α * (u i.succ - u i.castSucc)))) μ := by
  let f : Ω → Fin m → ℕ := fun ω i ↦
    renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω
  -- Proof comment: the countable-codomain packaging is already in place, so it remains to supply
  -- null-measurable singleton fibers and the exact singleton masses.
  refine hasLaw_of_countable_preimage_singleton
    (f := f)
    (ν := Measure.pi (fun i : Fin m ↦ poissonMeasure (α * (u i.succ - u i.castSucc)))) ?_ ?_
  · intro k
    simpa [f, Set.preimage, Set.mem_singleton_iff] using
      renewalIncrementFinGrid_singletonFiber_nullMeasurable_of_iid_exponential
        μ α W hW_iid hW0_law u k
  · intro k
    simpa [f, Set.preimage, Set.mem_singleton_iff] using
      zeroAnchoredRenewalIncrementFinGrid_singletonMassOfIidExponential
        μ α W hW_iid hW0_law hα u hu0 hu k

/-- The renewal increment vector over a finite monotone grid has the
product Poisson law with rates given by the grid spacings. -/
theorem renewalProcess_finGrid_hasLaw_pi_poisson
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α)
    {m : ℕ} (u : Fin (m + 1) → NNReal) (hu : Monotone u) :
    HasLaw
      (fun ω ↦ fun i : Fin m ↦
        renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω)
      (Measure.pi (fun i : Fin m ↦ poissonMeasure (α * (u i.succ - u i.castSucc)))) μ := by

  let v : Fin (m + 2) → NNReal := Fin.cons 0 u
  have hAugLaw :
      HasLaw
        (fun ω ↦ fun i : Fin (m + 1) ↦
          renewalProcess W (v i.succ) ω - renewalProcess W (v i.castSucc) ω)
        (Measure.pi (fun i : Fin (m + 1) ↦ poissonMeasure (α * (v i.succ - v i.castSucc)))) μ := by
    have hv : Monotone v := by
      refine (Fin.monotone_iff_le_succ (f := v)).2 ?_
      intro i
      cases i using Fin.cases with
      | zero =>
          simp [v]
      | succ j =>
          simpa [v] using hu (Fin.castSucc_le_succ j)
    -- Proof comment: the augmented grid `v = 0 :: u` is zero-anchored, so the packaged
    -- zero-anchored finite-grid law applies directly.
    exact
      zeroAnchoredRenewalIncrementFinGridHasLawPiPoissonOfIidExponential
        μ α W hW_iid hW0_law hα v rfl hv
  let split :
      (Fin (m + 1) → ℕ) ≃ᵐ ℕ × (Fin m → ℕ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) 0
  have hSplitProjLaw :
      HasLaw
        (fun x : Fin (m + 1) → ℕ ↦ split x)
        ((poissonMeasure (α * (v (0 : Fin (m + 1)).succ - v (0 : Fin (m + 1)).castSucc))).prod
          (Measure.pi
            (fun i : Fin m ↦
              poissonMeasure (α * (v ((0 : Fin (m + 1)).succAbove i).succ -
                v ((0 : Fin (m + 1)).succAbove i).castSucc)))))
        (Measure.pi (fun i : Fin (m + 1) ↦ poissonMeasure (α * (v i.succ - v i.castSucc)))) := by
    -- Proof comment: `piFinSuccAbove` separates the first coordinate of the augmented increment
    -- vector from its successor tail.
    exact
      (measurePreserving_piFinSuccAbove
        (α := fun _ : Fin (m + 1) ↦ ℕ)
        (μ := fun i : Fin (m + 1) ↦ poissonMeasure (α * (v i.succ - v i.castSucc)))
        0).hasLaw
  have hTailProjLaw :
      HasLaw
        Prod.snd
        (Measure.pi (fun i : Fin m ↦ poissonMeasure (α * (v i.succ.succ - v i.succ.castSucc))))
        ((poissonMeasure (α * (v (0 : Fin (m + 1)).succ - v (0 : Fin (m + 1)).castSucc))).prod
          (Measure.pi (fun i : Fin m ↦ poissonMeasure (α * (v i.succ.succ - v i.succ.castSucc))))) :=
      by
        refine ⟨measurable_snd.aemeasurable, ?_⟩
        -- Proof comment: under a product law, forgetting the first coordinate preserves the tail
        -- product law.
        simpa using
          (Measure.map_snd_prod
            (μ := poissonMeasure (α * (v (0 : Fin (m + 1)).succ - v (0 : Fin (m + 1)).castSucc)))
            (ν := Measure.pi
              (fun i : Fin m ↦ poissonMeasure (α * (v i.succ.succ - v i.succ.castSucc)))))
  have hTailLaw :
      HasLaw
        (fun ω ↦ fun i : Fin m ↦
          renewalProcess W (v i.succ.succ) ω - renewalProcess W (v i.succ.castSucc) ω)
        (Measure.pi (fun i : Fin m ↦ poissonMeasure (α * (v i.succ.succ - v i.succ.castSucc)))) μ :=
    (hTailProjLaw.fun_comp (hSplitProjLaw.fun_comp hAugLaw)).congr <| by
      -- Proof comment: after splitting off coordinate `0`, the second component is literally the
      -- successor tail of the augmented increment vector.
      filter_upwards [] with ω
      funext i
      have htail :=
        congrFun
          (piFinSuccAbove_zero_snd_eq_tail (m := m))
          (fun j : Fin (m + 1) ↦
            renewalProcess W (v j.succ) ω - renewalProcess W (v j.castSucc) ω)
      exact (congrFun htail i).symm
  -- Proof comment: on the augmented grid `v = 0 :: u`, the successor-tail increment vector is
  -- exactly the original increment vector over `u`.
  simpa [v] using hTailLaw

/-- Under the i.i.d. exponential hypotheses, the renewal counting
process has independent increments. -/
theorem renewalProcess_hasIndepIncrements
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    HasIndepIncrements (renewalProcess W) μ := by
  intro n t ht
  have hGridLaw :
      HasLaw
        (fun ω ↦ fun i : Fin n ↦
          renewalProcess W (t i.succ) ω - renewalProcess W (t i.castSucc) ω)
        (Measure.pi (fun i : Fin n ↦ poissonMeasure (α * (t i.succ - t i.castSucc)))) μ :=
    renewalProcess_finGrid_hasLaw_pi_poisson μ α W hW_iid hW0_law hα t ht
  have hmeas :
      ∀ i : Fin n,
        AEMeasurable
          (fun ω ↦ renewalProcess W (t i.succ) ω - renewalProcess W (t i.castSucc) ω)
          μ := by
    intro i
    -- Proof comment: each coordinate increment is an evaluation of the finite-grid increment
    -- vector, so its measurability comes from the vector-valued law.
    exact (measurable_pi_apply i).aemeasurable.comp_aemeasurable hGridLaw.aemeasurable
  have hcoordLaw :
      ∀ i : Fin n,
        HasLaw
          (fun ω ↦ renewalProcess W (t i.succ) ω - renewalProcess W (t i.castSucc) ω)
          (poissonMeasure (α * (t i.succ - t i.castSucc))) μ := by
    intro i
    have hevalLaw :
        HasLaw
          (Function.eval i)
          (poissonMeasure (α * (t i.succ - t i.castSucc)))
          (Measure.pi (fun j : Fin n ↦ poissonMeasure (α * (t j.succ - t j.castSucc)))) := by
      exact
        (measurePreserving_eval
          (fun j : Fin n ↦ poissonMeasure (α * (t j.succ - t j.castSucc))) i).hasLaw
    -- Proof comment: evaluate the product-law vector at coordinate `i`.
    simpa [Function.comp] using hevalLaw.fun_comp hGridLaw
  have hcoordMap :
      (fun i : Fin n ↦
        Measure.map
          (fun ω ↦ renewalProcess W (t i.succ) ω - renewalProcess W (t i.castSucc) ω)
          μ) =
        fun i : Fin n ↦ poissonMeasure (α * (t i.succ - t i.castSucc)) := by
    funext i
    exact (hcoordLaw i).map_eq
  -- Local instance justification (proof-local temporary data): The finite-grid product law supplies probability of μ, required by the product-map characterization of independent increments.
  letI : IsProbabilityMeasure μ := hGridLaw.isProbabilityMeasure
  -- Proof comment: once the finite-grid increment vector has the product law, independence is
  -- exactly the standard product-measure characterization.
  refine (iIndepFun_iff_map_fun_eq_pi_map hmeas).2 ?_
  simpa [hcoordMap] using hGridLaw.map_eq

/-- Under the i.i.d. exponential hypotheses, each strict increment of the
renewal counting process has the expected Poisson law. -/
theorem renewalProcess_increment_hasLaw_poisson
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    ∀ ⦃s t : NNReal⦄, s < t →
      HasLaw (fun ω ↦ renewalProcess W t ω - renewalProcess W s ω)
        (poissonMeasure (α * (t - s))) μ := by
  intro s t hst
  let u : Fin 2 → NNReal := Fin.cons s (fun _ ↦ t)
  have hu : Monotone u := by
    refine (Fin.monotone_iff_le_succ (f := u)).2 ?_
    intro i
    fin_cases i
    simpa [u] using (le_of_lt hst)
  have hGridLaw :
      HasLaw
        (fun ω ↦ fun i : Fin 1 ↦
          renewalProcess W (u i.succ) ω - renewalProcess W (u i.castSucc) ω)
        (Measure.pi (fun i : Fin 1 ↦ poissonMeasure (α * (u i.succ - u i.castSucc)))) μ :=
    renewalProcess_finGrid_hasLaw_pi_poisson μ α W hW_iid hW0_law hα u hu
  have hevalLaw :
      HasLaw
        (Function.eval (0 : Fin 1))
        (poissonMeasure (α * (u (0 : Fin 1).succ - u (0 : Fin 1).castSucc)))
        (Measure.pi
          (fun i : Fin 1 ↦ poissonMeasure (α * (u i.succ - u i.castSucc)))) := by
    exact
      (measurePreserving_eval
        (fun i : Fin 1 ↦ poissonMeasure (α * (u i.succ - u i.castSucc))) (0 : Fin 1)).hasLaw
  have hcoordLaw :
      HasLaw
        (fun ω ↦ renewalProcess W (u (0 : Fin 1).succ) ω -
          renewalProcess W (u (0 : Fin 1).castSucc) ω)
        (poissonMeasure (α * (u (0 : Fin 1).succ - u (0 : Fin 1).castSucc))) μ := by
    -- Proof comment: the unique coordinate of the `Fin 1` increment vector is the desired single
    -- interval increment.
    simpa [Function.comp] using hevalLaw.fun_comp hGridLaw
  simpa [u] using hcoordLaw

/-- The canonical renewal counting representative agrees almost
surely with the raw textbook `sInf` count under the i.i.d. exponential hypotheses. -/
theorem ae_renewalCount_eq_renewalProcess
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_meas : ∀ n, Measurable (W n))
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    ∀ᵐ ω ∂μ, ∀ t, renewalCount W t ω = renewalProcess W t ω := by
  filter_upwards
    [ae_arrivalTime_strictMono_and_tendsto_of_iid_exponential μ α W hW_iid hW0_law hα]
    with ω hω
  intro t
  have h_first_arrival : 0 < arrivalTime W 1 ω := by
    -- Proof comment: the almost-sure strict-monotonicity event yields the positive first
    -- arrival-time hypothesis needed to select the raw-count branch.
    simpa [arrivalTime_zero] using hω.1 (show 0 < 1 by omega)
  -- Proof comment: on the genuine renewal event, the public representative agrees pointwise with
  -- the textbook `sInf` count.
  exact (renewalProcess_eq_renewalCount W h_first_arrival hω.2).symm

/-- For measurable i.i.d. real interarrivals with exponential law of positive rate `α`,
the renewal process is a Poisson process with intensity `α`. -/
theorem renewalProcess_isPoissonProcess
    (μ : Measure Ω) (α : NNReal) (W : ℕ → Ω → ℝ)
    (hW_meas : ∀ n, Measurable (W n))
    (hW_iid : IsIID W μ)
    (hW0_law : HasLaw (W 0) (expMeasure α) μ)
    (hα : 0 < α) :
    IsPoissonProcess α μ (renewalProcess W) := by
  -- Proof comment: once the canonical representative is known to be stochastic, zero-started,
  -- monotone, and to satisfy the two textbook increment axioms, the owner constructor packages it
  -- as a Poisson process.
  refine isPoissonProcess_of_textbook
    (hstochastic := renewalProcess_isStochasticProcess W hW_meas)
    (hzero := renewalProcess_zero W)
    (hmono := renewalProcess_monotone W)
    (hindep :=
      renewalProcess_hasIndepIncrements μ α W hW_iid hW0_law hα)
    (hpoisson :=
      renewalProcess_increment_hasLaw_poisson μ α W hW_iid hW0_law hα)

end ProbabilityTheory
