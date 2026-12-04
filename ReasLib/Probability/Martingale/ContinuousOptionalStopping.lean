/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

import Mathlib

/-!
# Optional stopping for continuous martingales

This module imports continuous-time sampling results. They cover dyadic
approximation of stopping times, preservation of the martingale property
under bounded stopping, expectation identities for stopped values, and
stopping of continuous local martingales.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section
universe u
namespace ProbabilityTheory.ContinuousOptionalStopping
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration NNReal mΩ}

/-- stopping a continuous sample path keeps it continuous. -/
lemma continuous_stoppedProcess_of_continuous
    {X : NNReal → Ω → ℝ} (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → ENNReal} :
    ∀ ω : Ω, Continuous fun t : NNReal ↦ stoppedProcess X σ t ω := by
  intro ω
  have hfinite : ∀ t : NNReal, min (t : ENNReal) (σ ω) ≠ ∞ := fun t ↦
    ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
  let clipped : NNReal → {s : ENNReal | s ≠ ∞} := fun t ↦
    ⟨min (t : ENNReal) (σ ω), hfinite t⟩
  have hclipped : Continuous clipped := by
    -- Proof comment: the clipped time is the minimum of the identity path and the constant level
    -- `σ ω`, viewed inside the finite part of `ENNReal`.
    exact (ENNReal.continuous_coe.inf continuous_const).subtype_mk hfinite
  have htime : Continuous fun t : NNReal ↦ WithTop.untop (clipped t).1 (clipped t).2 := by
    exact (WithTop.continuous_untop.comp hclipped)
  have hEq :
      (fun t : NNReal ↦ stoppedProcess X σ t ω) =
        fun t : NNReal ↦ X (WithTop.untop (clipped t).1 (clipped t).2) ω := by
    funext t
    change X ((min (t : ENNReal) (σ ω)).untopA) ω =
      X (WithTop.untop (min (t : ENNReal) (σ ω)) (hfinite t)) ω
    rw [WithTop.untopA_eq_untop (hfinite t)]
    rfl
  -- Proof comment: `stoppedProcess` is the original path precomposed with the clipped time.
  rw [hEq]
  exact (hX_cont ω).comp htime

/-- the bounded stop `σ ∧ t` is exactly the time-`t` slice of the
stopped process `X^σ`. -/
private lemma stoppedValue_min_const_eq_stoppedProcess
    {X : NNReal → Ω → ℝ} {σ : Ω → ENNReal} {t : NNReal} :
    stoppedValue X (fun ω ↦ min (σ ω) (t : ENNReal)) =
      stoppedProcess X σ t := by
  ext ω
  change X (min (σ ω) (t : ENNReal)).untopA ω =
    X (min (t : ENNReal) (σ ω)).untopA ω
  -- Proof comment: both sides evaluate `X` at the same clipped time, up to commutativity of
  -- `min`.
  rw [min_comm]

/-- dyadic ceiling approximation of a finite nonnegative random time. -/
private def dyadicCeilApprox (n : ℕ) (τ : Ω → NNReal) : Ω → NNReal :=
  fun ω ↦
    ((Nat.ceil ((((2 : NNReal) ^ n) * τ ω : NNReal) : ℝ) : NNReal) /
      ((2 : NNReal) ^ n))

/-- the dyadic ceiling event `{dyadicCeilApprox n τ ≤ t}` rewrites as
the original stopping event at the dyadic predecessor of `t`. -/
private lemma dyadicCeilApprox_event_le_eq (n : ℕ) (τ : Ω → NNReal) (t : NNReal) :
    {ω | (dyadicCeilApprox n τ ω : ENNReal) ≤ t} =
      {ω | (τ ω : ENNReal) ≤
        ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal) /
          ((2 : NNReal) ^ n))} := by
  ext ω
  have hbody :
      dyadicCeilApprox n τ ω ≤ t ↔
        τ ω ≤
          ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal) /
            ((2 : NNReal) ^ n)) := by
    let c : NNReal := (2 : NNReal) ^ n
    have hc_pos : 0 < c := by
      -- Proof comment: the dyadic mesh denominator is strictly positive.
      dsimp [c]
      positivity
    have h_div :
        dyadicCeilApprox n τ ω ≤ t ↔
          (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤ c * t := by
      -- Proof comment: multiply by the positive dyadic scale to remove the denominator.
      dsimp [dyadicCeilApprox, c]
      rw [div_le_iff₀ hc_pos]
      simpa [c, mul_comm]
    have h_ceil_floor :
        (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤ c * t ↔
          Nat.ceil (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) := by
      constructor
      · intro h
        have hreal : ((Nat.ceil (((c * τ ω : NNReal) : ℝ)) : ℕ) : ℝ) ≤ (((c * t : NNReal) : ℝ)) := by
          exact_mod_cast h
        exact Nat.le_floor hreal
      · intro h
        have hnn :
            (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤
              (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) := by
          exact_mod_cast h
        exact le_trans hnn <| by
          have hfloorReal :
              (((Nat.floor (((c * t : NNReal) : ℝ)) : ℕ) : ℝ)) ≤ (((c * t : NNReal) : ℝ)) := by
            exact Nat.floor_le (show 0 ≤ (((c * t : NNReal) : ℝ)) by positivity)
          exact_mod_cast hfloorReal
    have h_floor_div :
        Nat.ceil (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) ↔
          τ ω ≤ (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) / c := by
      constructor
      · intro h
        have hreal : (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) := by
          exact (Nat.ceil_le.mp h)
        have hnn' : c * τ ω ≤ (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) := by
          exact_mod_cast hreal
        exact (le_div_iff₀ hc_pos).2 (by simpa [mul_comm] using hnn')
      · intro h
        have hnn' : c * τ ω ≤ (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) := by
          have hmul := (le_div_iff₀ hc_pos).1 h
          simpa [mul_comm] using hmul
        have hreal : (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) := by
          exact_mod_cast hnn'
        exact Nat.ceil_le.2 hreal
    -- Proof comment: the dyadic ceiling only asks whether `τ` already fell below the latest mesh
    -- point not exceeding `t`.
    exact h_div.trans (h_ceil_floor.trans h_floor_div)
  exact_mod_cast hbody

/-- dyadic ceiling approximations of `NNReal`-valued stopping times are
still stopping times. -/
private lemma dyadicCeilApprox_isStoppingTime {τ : Ω → NNReal}
    (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : ENNReal)) (n : ℕ) :
    IsStoppingTime ℱ fun ω ↦ (dyadicCeilApprox n τ ω : ENNReal) := by
  intro t
  let q : NNReal :=
    ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal) / ((2 : NNReal) ^ n))
  have hpow_pos : 0 < (2 : NNReal) ^ n := by
    -- Proof comment: the dyadic scale is positive, so dividing by it preserves order.
    positivity
  have hq_le_t : q ≤ t := by
    -- Proof comment: the dyadic predecessor never exceeds the original threshold.
    dsimp [q]
    refine (div_le_iff₀ hpow_pos).2 ?_
    have hfloor :
        ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal)) ≤
          ((2 : NNReal) ^ n) * t := by
      have hfloorReal :
          (((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ)) : ℕ) : ℝ) ≤
            ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) := by
        exact Nat.floor_le (show 0 ≤ ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) by positivity)
      exact_mod_cast hfloorReal
    simpa [mul_comm] using hfloor
  -- Proof comment: rewrite the dyadic event through the original stopping time and then move it
  -- down along the filtration monotonicity `q ≤ t`.
  change MeasurableSet[ℱ t] {ω | (dyadicCeilApprox n τ ω : ENNReal) ≤ (t : ENNReal)}
  rw [dyadicCeilApprox_event_le_eq]
  have he : (q : ENNReal) = _ := ENNReal.coe_div (p := (Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal)) hpow_pos.ne'
  simp only [ENNReal.coe_pow] at he
  rw [← he]
  exact (ℱ.mono hq_le_t) _ (hτ.measurableSet_le q)

/-- every dyadic ceiling approximation has countable range. -/
private lemma dyadicCeilApprox_countableRange (n : ℕ) (τ : Ω → NNReal) :
    (Set.range fun ω ↦ (dyadicCeilApprox n τ ω : ENNReal)).Countable := by
  refine
    ((Set.countable_range
      fun k : ℕ ↦ ((((k : NNReal) / ((2 : NNReal) ^ n)) : NNReal) : ENNReal))).mono ?_
  rintro _ ⟨ω, rfl⟩
  refine ⟨Nat.ceil ((((2 : NNReal) ^ n) * τ ω : NNReal) : ℝ), ?_⟩
  simp [dyadicCeilApprox]

/-- dyadic ceiling approximations converge pointwise to the underlying
finite stopping time. -/
private lemma dyadicCeilApprox_tendsto
    (ρ : Ω → NNReal) :
    ∀ ω, Tendsto (fun m ↦ dyadicCeilApprox m ρ ω) atTop (𝓝 (ρ ω)) := by
  intro ω
  have hEq :
      (fun m ↦ dyadicCeilApprox m ρ ω) =
        fun m ↦ (((Nat.ceil ((ρ ω : ℝ) * (2 : ℝ) ^ m) : ℕ) : NNReal) / (2 : NNReal) ^ m) := by
    funext m
    unfold dyadicCeilApprox
    congr 2
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (congrArg (fun x : NNReal ↦ (x : ℝ)) (mul_comm ((2 : NNReal) ^ m) (ρ ω)))
  -- Proof comment: this is the standard dyadic approximation
  -- `⌈ρ(ω) 2^m⌉ / 2^m → ρ(ω)`.
  rw [hEq]
  refine (NNReal.tendsto_coe).mp ?_
  simpa [Function.comp_def] using
    (tendsto_nat_ceil_mul_div_atTop (a := (ρ ω : ℝ))
      (show 0 ≤ (ρ ω : ℝ) from (ρ ω).2)).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- continuity of a sample path turns pointwise convergence of finite
stopping times into convergence of the corresponding stopped values. -/
private lemma stoppedValue_tendsto_of_timeApprox
    {X : NNReal → Ω → ℝ}
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {ρm : ℕ → Ω → NNReal} {ρ : Ω → NNReal}
    (hρ : ∀ ω, Tendsto (fun m ↦ ρm m ω) atTop (𝓝 (ρ ω))) :
    ∀ ω,
      Tendsto
        (fun m ↦ stoppedValue X (fun ω' ↦ ((ρm m ω' : NNReal) : ENNReal)) ω)
        atTop
        (𝓝 (stoppedValue X (fun ω' ↦ ((ρ ω' : NNReal) : ENNReal)) ω)) := by
  intro ω
  -- Proof comment: for `NNReal`-valued stopping times, `stoppedValue` is evaluation at that
  -- finite time, so continuity of the sample path gives the limit immediately.
  exact ((hX_cont ω).tendsto (ρ ω)).comp (hρ ω)

/-- global `L¹` convergence controls the integrals over every restricted
measure `μ.restrict s`. -/
private lemma tendsto_restrictedIntegral_of_tendsto_L1
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {s : Set Ω}
    (hg : Integrable g μ) (hfi : ∀ n, Integrable (f n) μ)
    (hL1 : Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - g ω) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω in s, f n ω ∂μ) atTop (𝓝 (∫ ω in s, g ω ∂μ)) := by
  have hL1_restrict :
      Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - g ω) 1 (μ.restrict s)) atTop (𝓝 0) := by
    -- Proof comment: restricting the measure can only decrease the `L¹` seminorm of the
    -- difference, so the restricted seminorm still tends to zero.
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1 ?_ ?_
    · intro n
      exact bot_le
    · intro n
      exact eLpNorm_mono_measure (fun ω ↦ f n ω - g ω) Measure.restrict_le_self
  -- Proof comment: after transferring the `L¹` convergence to `μ.restrict s`, continuity of the
  -- integral on `L¹` yields convergence of the restricted integrals.
  exact tendsto_integral_of_L1' g
    (Filter.Eventually.of_forall fun n ↦ (hfi n).restrict) hL1_restrict

/-- the dyadic stopped slices at a fixed deterministic time converge in
`L¹` to the exact finite-stop slice, and the limit slice is integrable. -/
private lemma stoppedProcess_dyadicCeilApprox_limitData
    {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → NNReal}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : ENNReal))
    (r : NNReal) :
    Integrable (stoppedProcess X (fun ω ↦ (σ ω : ENNReal)) r) μ ∧
      Tendsto
        (fun m ↦
          eLpNorm
            (fun ω ↦
              stoppedProcess X (fun ω' ↦ (dyadicCeilApprox m σ ω' : ENNReal)) r ω -
                stoppedProcess X (fun ω' ↦ (σ ω' : ENNReal)) r ω)
            1 μ)
        atTop (𝓝 0) := by
  let τm : ℕ → Ω → ENNReal := fun m ω ↦
    min ((dyadicCeilApprox m σ ω : NNReal) : ENNReal) (r : ENNReal)
  let τ : Ω → ENNReal := fun ω ↦ min ((σ ω : NNReal) : ENNReal) (r : ENNReal)
  have hτm_stop : ∀ m, IsStoppingTime ℱ (τm m) := by
    intro m
    exact (dyadicCeilApprox_isStoppingTime (ℱ := ℱ) hσ m).min_const r
  have hτm_le : ∀ m ω, τm m ω ≤ (r : ENNReal) := by
    intro m ω
    exact min_le_right _ _
  have hτm_count : ∀ m, (Set.range (τm m)).Countable := by
    intro m
    refine
      ((dyadicCeilApprox_countableRange m σ).image fun u : ENNReal ↦ min u (r : ENNReal)).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨(dyadicCeilApprox m σ ω : ENNReal), ⟨ω, rfl⟩, rfl⟩
  have hCond :
      ∀ m, stoppedValue X (τm m) =ᵐ[μ] μ[X r | (hτm_stop m).measurableSpace] := by
    intro m
    -- Proof comment: each clipped dyadic stop is bounded by `r` and has countable range, so the
    -- countable-range optional sampling theorem identifies it with a conditional expectation.
    exact hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hτm_stop m) (hτm_le m) (hτm_count m)
  have hUIcond :
      UniformIntegrable
        (fun m : ℕ ↦ μ[X r | (hτm_stop m).measurableSpace]) 1 μ :=
    (hX.integrable r).uniformIntegrable_condExp fun m ↦ (hτm_stop m).measurableSpace_le
  have hUIstopped : UniformIntegrable (fun m : ℕ ↦ stoppedValue X (τm m)) 1 μ :=
    hUIcond.ae_eq fun m ↦ (hCond m).symm
  have hApprox :
      ∀ ω,
        Tendsto (fun m ↦ min (dyadicCeilApprox m σ ω) r) atTop (𝓝 (min (σ ω) r)) := by
    intro ω
    -- Proof comment: the dyadic times converge pointwise to `σ(ω)`, and the deterministic clip
    -- `x ↦ min x r` is continuous.
    exact ((continuous_id.min continuous_const).tendsto (σ ω)).comp
      (dyadicCeilApprox_tendsto σ ω)
  have hAeTendsto :
      ∀ᵐ ω ∂μ,
        Tendsto (fun m ↦ stoppedValue X (τm m) ω) atTop (𝓝 (stoppedValue X τ ω)) := by
    refine Filter.Eventually.of_forall ?_
    intro ω
    -- Proof comment: continuity of the sample path turns convergence of the clipped dyadic times
    -- into convergence of the corresponding stopped values.
    simpa [τm, τ] using
      stoppedValue_tendsto_of_timeApprox
        (X := X) hX_cont
        (ρm := fun m ω' ↦ min (dyadicCeilApprox m σ ω') r)
        (ρ := fun ω' ↦ min (σ ω') r) hApprox ω
  have hInt : Integrable (stoppedValue X τ) μ :=
    hUIstopped.integrable_of_ae_tendsto hAeTendsto
  have hL1 :
      Tendsto
        (fun m ↦ eLpNorm (fun ω ↦ stoppedValue X (τm m) ω - stoppedValue X τ ω) 1 μ)
        atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun m ↦ hUIstopped.aestronglyMeasurable m)
      (memLp_one_iff_integrable.2 hInt) hUIstopped.unifIntegrable hAeTendsto
  have hτ_eq :
      stoppedValue X τ = stoppedProcess X (fun ω ↦ (σ ω : ENNReal)) r := by
    exact
      (stoppedValue_min_const_eq_stoppedProcess
        (X := X) (σ := fun ω ↦ (σ ω : ENNReal)) (t := r))
  have hτm_eq :
      ∀ m, stoppedValue X (τm m) =
        stoppedProcess X (fun ω ↦ (dyadicCeilApprox m σ ω : ENNReal)) r := by
    intro m
    exact
      (stoppedValue_min_const_eq_stoppedProcess
        (X := X) (σ := fun ω ↦ (dyadicCeilApprox m σ ω : ENNReal)) (t := r))
  constructor
  · -- Proof comment: the exact bounded-time slice is the integrable limit of the uniformly
    -- integrable dyadic stopped slices.
    simpa [hτ_eq] using hInt
  · -- Proof comment: rewrite the stopped-value convergence back into the stopped-process normal
    -- form at time `r`.
    simpa [hτ_eq, hτm_eq] using hL1

/-- a finite stopping time yields an integrable stopped slice at every
deterministic time. -/
private lemma integrable_stoppedProcess_of_finiteStoppingTime
    {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → NNReal}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : ENNReal))
    (r : NNReal) :
    Integrable (stoppedProcess X (fun ω ↦ (σ ω : ENNReal)) r) μ := by
  -- Proof comment: this is the integrability component of the dyadic `L¹` approximation package.
  exact (stoppedProcess_dyadicCeilApprox_limitData
    (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσ r).1

/-- dyadic ceiling approximations of a finite stopping time converge in
`L¹` to the exact stopped slice at each deterministic time. -/
private lemma stoppedProcess_dyadicCeilApprox_tendsto_L1
    {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → NNReal}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : ENNReal))
    (r : NNReal) :
    Tendsto
      (fun m ↦
        eLpNorm
          (fun ω ↦
            stoppedProcess X (fun ω' ↦ (dyadicCeilApprox m σ ω' : ENNReal)) r ω -
              stoppedProcess X (fun ω' ↦ (σ ω' : ENNReal)) r ω)
          1 μ)
      atTop (𝓝 0) := by
  -- Proof comment: this is the `L¹` convergence component of the fixed-time dyadic approximation
  -- package.
  exact (stoppedProcess_dyadicCeilApprox_limitData
    (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσ r).2

/-- a continuous martingale stays a martingale after stopping at a
countable-range stopping time. -/
private lemma martingale_stoppedProcess_of_martingale_of_countableRangeStoppingTime
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ)
    (hσ_count : (Set.range σ).Countable) :
    Martingale (stoppedProcess X σ) ℱ μ := by
  refine ⟨hX.stronglyAdapted.stoppedProcess hX_cont hσ, ?_⟩
  intro s t hst
  let τs : Ω → ENNReal := fun ω ↦ min (σ ω) (s : ENNReal)
  let τt : Ω → ENNReal := fun ω ↦ min (σ ω) (t : ENNReal)
  have hst' : (s : ENNReal) ≤ (t : ENNReal) := by
    exact_mod_cast hst
  have hτs_stop : IsStoppingTime ℱ τs := hσ.min_const s
  have hτt_stop : IsStoppingTime ℱ τt := hσ.min_const t
  have hτs_le : ∀ ω, τs ω ≤ (s : ENNReal) := fun ω ↦ min_le_right _ _
  have hτt_le : ∀ ω, τt ω ≤ (t : ENNReal) := fun ω ↦ min_le_right _ _
  have hτs_le_τt : τs ≤ τt := fun ω ↦ min_le_min_left _ hst'
  have hτs_count : (Set.range τs).Countable := by
    refine ((hσ_count.image fun u : ENNReal ↦ min u (s : ENNReal))).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨σ ω, ⟨ω, rfl⟩, rfl⟩
  have hτt_count : (Set.range τt).Countable := by
    refine ((hσ_count.image fun u : ENNReal ↦ min u (t : ENNReal))).mono ?_
    rintro _ ⟨ω, rfl⟩
    exact ⟨σ ω, ⟨ω, rfl⟩, rfl⟩
  have hStoppedCond := hX.stoppedValue_ae_eq_condExp_of_le_of_countable_range
    hτt_stop hτs_stop hτs_le_τt hτt_le hτt_count hτs_count
  have hCover : Set.univ = ⋃ i ∈ Set.range τs, {ω : Ω | τs ω = i} := by
    ext ω
    simp only [Set.mem_univ, Set.mem_range, Set.iUnion_exists, Set.iUnion_iUnion_eq',
      Set.mem_iUnion, Set.mem_ofPred_eq, exists_apply_eq_apply']
  have hStoppedEq :
      μ[stoppedValue X τt | ℱ s] =ᵐ[μ] stoppedValue X τs := by
    -- Proof comment: instead of rewriting the stopping-time sigma-algebra globally, split
    -- over the atoms `{τ ∧ s = i}` where the conditional expectations have the same owner.
    nth_rw 1 [← @Measure.restrict_univ Ω _ μ]
    rw [hCover, ae_eq_restrict_biUnion_iff _ hτs_count]
    intro i hi
    by_cases his : i = (s : ENNReal)
    · subst his
      have hRestrict :
          μ[stoppedValue X τt | hτs_stop.measurableSpace] =ᵐ[μ.restrict {ω : Ω | τs ω = (s : ENNReal)}]
            μ[stoppedValue X τt | ℱ s] := by
        exact
          (MeasureTheory.condExp_stopping_time_ae_eq_restrict_eq_of_countable_range
            (μ := μ) (ℱ := ℱ) (f := stoppedValue X τt) (τ := τs) hτs_stop hτs_count s)
      exact hRestrict.symm.trans (ae_restrict_of_ae hStoppedCond.symm)
    · have hi_le_s : i ≤ (s : ENNReal) := by
        rcases hi with ⟨ω, rfl⟩
        exact min_le_right _ _
      have hi_le_t : i ≤ (t : ENNReal) := hi_le_s.trans hst'
      have hi_fin : i ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hi_le_s
      have hi_untop_le_s : i.untopA ≤ s :=
        (WithTop.untopA_le_iff (x := i) (hx := hi_fin)).2 hi_le_s
      let slice : Set Ω := {ω : Ω | τs ω = i}
      have hslice_meas_i :
          MeasurableSet[ℱ i.untopA] slice := by
        have hslice_hτs :
            MeasurableSet[hτs_stop.measurableSpace] (Set.univ ∩ {ω : Ω | τs ω = (i.untopA : ENNReal)}) := by
          rw [Set.univ_inter]
          exact hτs_stop.measurableSet_eq' i.untopA
        have hslice_eq :
            slice = {ω : Ω | τs ω = (i.untopA : ENNReal)} := by
          have hcoei : ((i.untopA : NNReal) : ENNReal) = i := by
            rw [WithTop.untopA_eq_untop hi_fin]
            exact WithTop.coe_untop i hi_fin
          ext ω
          constructor
          · intro hω
            have hτs_eq : τs ω = i := by simpa [slice] using hω
            simpa [hcoei] using hτs_eq
          · intro hω
            have hτs_eq : τs ω = (i.untopA : ENNReal) := hω
            have : τs ω = i := by simpa [hcoei] using hτs_eq
            simpa [slice] using this
        rw [hslice_eq]
        have H := (hτs_stop.measurableSet_inter_eq_iff Set.univ i.untopA).mp hslice_hτs
        rw [Set.univ_inter] at H
        exact H
      have hslice_meas_s :
          MeasurableSet[ℱ s] slice := by
        exact (ℱ.mono hi_untop_le_s) _ hslice_meas_i
      have hslice_ambient : MeasurableSet slice := by
        exact (ℱ.le s) _ hslice_meas_s
      have hXi_meas : StronglyMeasurable[ℱ s] (fun ω ↦ X i.untopA ω) :=
        (hX.stronglyMeasurable i.untopA).mono (ℱ.mono hi_untop_le_s)
      have hXi_cond :
          μ[(fun ω ↦ X i.untopA ω) | ℱ s] =ᵐ[μ] fun ω ↦ X i.untopA ω := by
        rw [condExp_of_stronglyMeasurable (ℱ.le s) hXi_meas (hX.integrable i.untopA)]
      have hLeftAtom :
          stoppedValue X τt =ᵐ[μ.restrict slice] fun ω ↦ X i.untopA ω := by
        exact (ae_restrict_iff' hslice_ambient).2 <| Filter.Eventually.of_forall fun ω hω ↦ by
          have hτs_eq : τs ω = i := by simpa [slice] using hω
          have hσ_eq : σ ω = i := by
            by_cases hσ_le_s : σ ω ≤ (s : ENNReal)
            · simpa [τs, min_eq_left hσ_le_s] using hτs_eq
            · have hs_le_σ : (s : ENNReal) ≤ σ ω := le_of_not_ge hσ_le_s
              have : (s : ENNReal) = i := by
                calc
                  (s : ENNReal) = min (σ ω) (s : ENNReal) := by
                    symm
                    exact min_eq_right hs_le_σ
                  _ = i := hτs_eq
              exact False.elim (his this.symm)
          have hτt_eq : τt ω = i := by
            calc
              τt ω = min (σ ω) (t : ENNReal) := rfl
              _ = min i (t : ENNReal) := by rw [hσ_eq]
              _ = i := min_eq_left hi_le_t
          simp [stoppedValue, hτt_eq, hi_fin]
      have hRightAtom :
          stoppedValue X τs =ᵐ[μ.restrict slice] fun ω ↦ X i.untopA ω := by
        exact (ae_restrict_iff' hslice_ambient).2 <| Filter.Eventually.of_forall fun ω hω ↦ by
          have hτs_eq : τs ω = i := by simpa [slice] using hω
          simp [stoppedValue, hτs_eq, hi_fin]
      have hIndicatorInput :
          slice.indicator (stoppedValue X τt) =ᵐ[μ]
            slice.indicator (fun ω ↦ X i.untopA ω) := by
        exact (ae_eq_restrict_iff_indicator_ae_eq hslice_ambient).1 hLeftAtom
      have hIndicatorInt :
          Integrable (slice.indicator (stoppedValue X τt)) μ := by
        exact ((hX.integrable i.untopA).indicator hslice_ambient).congr hIndicatorInput.symm
      have hStoppedIndicator :
          μ[slice.indicator (stoppedValue X τt) | ℱ s] =ᵐ[μ]
            slice.indicator (μ[stoppedValue X τt | ℱ s]) := by
        exact MeasureTheory.condExp_indicator (μ := μ) (m := ℱ s)
          (integrable_condExp.congr (hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range hτt_stop hτt_le hτt_count).symm) hslice_meas_s
      have hFixedIndicator :
          μ[slice.indicator (fun ω ↦ X i.untopA ω) | ℱ s] =ᵐ[μ]
            slice.indicator (fun ω ↦ X i.untopA ω) := by
        rw [condExp_of_stronglyMeasurable (ℱ.le s)]
        · exact hXi_meas.indicator hslice_meas_s
        · exact (hX.integrable i.untopA).indicator hslice_ambient
      have hIndicatorEq :
          slice.indicator (μ[stoppedValue X τt | ℱ s]) =ᵐ[μ]
            slice.indicator (fun ω ↦ X i.untopA ω) := by
        exact hStoppedIndicator.symm.trans ((condExp_congr_ae hIndicatorInput).trans hFixedIndicator)
      have hRightIndicator :
          slice.indicator (stoppedValue X τs) =ᵐ[μ]
            slice.indicator (fun ω ↦ X i.untopA ω) := by
        exact (ae_eq_restrict_iff_indicator_ae_eq hslice_ambient).1 hRightAtom
      exact (ae_eq_restrict_iff_indicator_ae_eq hslice_ambient).2
        (hIndicatorEq.trans hRightIndicator.symm)
  have hLeftRewrite :
      μ[stoppedProcess X σ t | ℱ s] =ᵐ[μ] μ[stoppedValue X τt | ℱ s] := by
    -- Proof comment: rewrite the time-`t` stopped process as the stopped value at `τ ∧ t`
    -- before comparing conditional expectations.
    refine condExp_congr_ae ?_
    exact Filter.EventuallyEq.of_eq <| by
      exact
        (stoppedValue_min_const_eq_stoppedProcess (X := X) (σ := σ) (t := t)).symm
  have hRightRewrite :
      stoppedValue X τs =ᵐ[μ] stoppedProcess X σ s := by
    -- Proof comment: at time `s`, the stopped value at `τ ∧ s` is exactly the stopped process.
    exact Filter.EventuallyEq.of_eq <| by
      exact
        (stoppedValue_min_const_eq_stoppedProcess (X := X) (σ := σ) (t := s))
  -- Proof comment: transport the stopped-value martingale identity through the two explicit
  -- normalization rewrites.
  exact hLeftRewrite.trans (hStoppedEq.trans hRightRewrite)

/-- a bounded continuous martingale remains a martingale after stopping
at a deterministically bounded stopping time. -/
lemma martingale_stoppedProcess_of_martingale_of_boundedStoppingTime
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ)
    (hσ_bdd : ∃ T : NNReal, ∀ ω, σ ω ≤ T) :
    Martingale (stoppedProcess X σ) ℱ μ := by
  rcases hσ_bdd with ⟨T, hσ_le⟩
  have hσ_fin : ∀ ω, σ ω ≠ ∞ := fun ω ↦
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hσ_le ω)
  let σNN : Ω → NNReal := fun ω ↦ ENNReal.toNNReal (σ ω)
  have hσ_eq : (fun ω ↦ (σNN ω : ENNReal)) = σ := by
    funext ω
    simp [σNN, ENNReal.coe_toNNReal, hσ_fin ω]
  have hσNN : IsStoppingTime ℱ (fun ω ↦ (σNN ω : ENNReal)) := by
    rw [hσ_eq]
    exact hσ
  -- Route correction: the direct `stoppedValue_min_ae_eq_condExp` route still dead-ends on
  -- `LocallyFiniteOrder NNReal`. The repaired route now has the countable-range owner above, so
  -- the remaining work is only the dyadic lift from the finite representative of `σ`.
  let σm : ℕ → Ω → ENNReal := fun m ω ↦ (dyadicCeilApprox m σNN ω : ENNReal)
  have hDyadicOwner (m : ℕ) := by
    have hDyadicStop :
        IsStoppingTime ℱ (σm m) := by
      -- Proof comment: each dyadic ceiling of the finite representative remains a stopping time.
      simpa [σm] using dyadicCeilApprox_isStoppingTime (ℱ := ℱ) hσNN m
    exact martingale_stoppedProcess_of_martingale_of_countableRangeStoppingTime
      (ℱ := ℱ) (μ := μ) (X := X) (σ := σm m) hX hX_cont hDyadicStop
      (dyadicCeilApprox_countableRange m σNN)
  refine ⟨hX.stronglyAdapted.stoppedProcess hX_cont hσ, ?_⟩
  intro s t hst
  have hInt_s := by
    -- Proof comment: the exact time-`s` slice is integrable because it is the `L¹` limit of the
    -- dyadic stopped slices.
    simpa [hσ_eq] using
      integrable_stoppedProcess_of_finiteStoppingTime
        (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσNN s
  have hInt_t := by
    -- Proof comment: the same dyadic approximation argument applies to the time-`t` slice.
    simpa [hσ_eq] using
      integrable_stoppedProcess_of_finiteStoppingTime
        (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσNN t
  have hL1_s := by
    -- Proof comment: the dyadic stopped slices converge in `L¹` to the exact time-`s` slice.
    simpa [σm, hσ_eq] using
      stoppedProcess_dyadicCeilApprox_tendsto_L1
        (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσNN s
  have hL1_t := by
    -- Proof comment: the same fixed-time `L¹` bridge holds at time `t`.
    simpa [σm, hσ_eq] using
      stoppedProcess_dyadicCeilApprox_tendsto_L1
        (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσNN t
  have hStrongStopped : StronglyAdapted ℱ (stoppedProcess X σ) :=
    hX.stronglyAdapted.stoppedProcess hX_cont hσ
  -- Proof comment: characterize the conditional expectation at time `s` by equality of its set
  -- integrals on all `ℱ s`-measurable sets, passing the dyadic martingale identities to the limit.
  exact (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hInt_t
    (fun u _ _ ↦ hInt_s.integrableOn)
    (fun u hu _ ↦ by
      have hLimit_s :
          Tendsto (fun m ↦ ∫ ω in u, stoppedProcess X (σm m) s ω ∂μ) atTop
            (𝓝 (∫ ω in u, stoppedProcess X σ s ω ∂μ)) :=
        tendsto_restrictedIntegral_of_tendsto_L1
          (μ := μ) (s := u) hInt_s (fun m ↦ (hDyadicOwner m).integrable s) hL1_s
      have hLimit_t :
          Tendsto (fun m ↦ ∫ ω in u, stoppedProcess X (σm m) t ω ∂μ) atTop
            (𝓝 (∫ ω in u, stoppedProcess X σ t ω ∂μ)) :=
        tendsto_restrictedIntegral_of_tendsto_L1
          (μ := μ) (s := u) hInt_t (fun m ↦ (hDyadicOwner m).integrable t) hL1_t
      have hEqSeq :
          ∀ m, ∫ ω in u, stoppedProcess X (σm m) s ω ∂μ =
            ∫ ω in u, stoppedProcess X (σm m) t ω ∂μ := by
        intro m
        simpa using (hDyadicOwner m).setIntegral_eq hst hu
      have hLimit_t' :
          Tendsto (fun m ↦ ∫ ω in u, stoppedProcess X (σm m) s ω ∂μ) atTop
            (𝓝 (∫ ω in u, stoppedProcess X σ t ω ∂μ)) := by
        refine Tendsto.congr' ?_ hLimit_t
        exact Filter.Eventually.of_forall fun m ↦ (hEqSeq m).symm
      exact tendsto_nhds_unique hLimit_s hLimit_t')
    ((hStrongStopped s).aestronglyMeasurable)).symm



end ProbabilityTheory.ContinuousOptionalStopping
