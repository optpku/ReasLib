/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Probability.Process.Stopping
public import ReasLib.Probability.Process.Boundedness
public import ReasLib.Probability.Process.DyadicStopping
public import ReasLib.Probability.Martingale.Local
public import ReasLib.Probability.Martingale.DeterministicStopping
public import ReasLib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Notation
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.NthRewrite

/-!
# Stopping continuous martingales

Stopping preserves continuity of the sample paths. A continuous martingale remains a
martingale when stopped at a countable-range or deterministically bounded stopping time.
The bounded-time result uses `L¹` convergence of the dyadic approximations. A bounded
continuous martingale remains a martingale under arbitrary stopping.

The stopped value has its initial expectation when the stopping time is bounded, or
when the process is bounded and the stopping time is finite. Stopping also preserves
the local martingale property for continuous local martingales.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
noncomputable section
universe u
namespace ProbabilityTheory.ContinuousOptionalStopping
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration NNReal mΩ}

/-- Stopping a continuous sample path keeps it continuous. -/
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

/-- The dyadic stopped slices at a fixed deterministic time converge in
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

/-- A continuous martingale stopped at a finite stopping time has integrable slices. -/
lemma integrable_stoppedProcess_of_finiteStoppingTime
    {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → NNReal}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : ENNReal))
    (r : NNReal) :
    Integrable (stoppedProcess X (fun ω ↦ (σ ω : ENNReal)) r) μ := by
  -- Proof comment: this is the integrability component of the dyadic `L¹` approximation package.
  exact (stoppedProcess_dyadicCeilApprox_limitData
    (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσ r).1

/-- Dyadic ceiling approximations of a finite stopping time converge in
`L¹` to the exact stopped slice at each deterministic time. -/
lemma stoppedProcess_dyadicCeilApprox_tendsto_L1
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

/-- A continuous martingale stays a martingale after stopping at a
countable-range stopping time. -/
lemma martingale_stoppedProcess_of_countable_range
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

/-- A continuous martingale remains a martingale after stopping at a deterministically
bounded stopping time. -/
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
  let σm : ℕ → Ω → ENNReal := fun m ω ↦ (dyadicCeilApprox m σNN ω : ENNReal)
  have hDyadicOwner (m : ℕ) := by
    have hDyadicStop :
        IsStoppingTime ℱ (σm m) := by
      -- Proof comment: each dyadic ceiling of the finite representative remains a stopping time.
      simpa [σm] using dyadicCeilApprox_isStoppingTime (ℱ := ℱ) hσNN m
    exact martingale_stoppedProcess_of_countable_range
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

namespace ProbabilityTheory

export ProbabilityTheory.ContinuousOptionalStopping (continuous_stoppedProcess_of_continuous)

open ContinuousOptionalStopping

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration NNReal mΩ} {M : NNReal → Ω → ℝ}

private lemma stoppedProcess_nnreal_zero (X : NNReal → Ω → ℝ) (σ : Ω → ENNReal) :
    stoppedProcess X σ 0 = X 0 := by
  funext ω
  change X (min ((0 : NNReal) : ENNReal) (σ ω)).untopA ω = X 0 ω
  rw [min_eq_left (show ((0 : NNReal) : ENNReal) ≤ σ ω from bot_le)]
  rfl

private lemma martingale_stoppedProcess_of_bounded_of_boundedStoppingTime
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    (_hbounded : IsBoundedProcess X) {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ)
    (hσ_bdd : ∃ T : NNReal, ∀ ω, σ ω ≤ T) :
    Martingale (stoppedProcess X σ) ℱ μ := by
  -- Proof comment: the extra deterministic boundedness hypothesis is not used; this lemma is just
  -- the bounded-process specialization of the central bounded-stop martingale bridge above.
  exact martingale_stoppedProcess_of_martingale_of_boundedStoppingTime
    (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hσ hσ_bdd

/-- Stopping preserves the martingale property for deterministically bounded continuous martingales. -/
lemma martingale_stoppedProcess_of_bounded
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    (hbounded : IsBoundedProcess X) {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ) :
    Martingale (stoppedProcess X σ) ℱ μ := by
  have hLocal : IsLocalMartingale ℱ μ (stoppedProcess X σ) :=
    (isLocalMartingale_iff (ℱ := ℱ) (μ := μ) (M := stoppedProcess X σ)).2
      ⟨(hX.stronglyAdapted.stoppedProcess hX_cont hσ).adapted,
        fun n _ ↦ (n : ENNReal),
        by
          refine (isLocalizingSequence_iff (ℱ := ℱ) (μ := μ)
              (M := stoppedProcess X σ) (τs := fun n _ ↦ (n : ENNReal))).2
            ⟨?_, ?_, ?_⟩
          · intro n
            -- Proof comment: deterministic horizons are stopping times.
            change IsStoppingTime ℱ (fun _ ↦ WithTop.some (n : NNReal))
            exact isStoppingTime_const ℱ (n : NNReal)
          · refine Filter.Eventually.of_forall fun ω ↦ ?_
            refine ⟨fun a b hab ↦ ?_, ?_⟩
            · change (a : ENNReal) ≤ (b : ENNReal)
              exact_mod_cast hab
            · exact ENNReal.tendsto_nat_nhds_top
          · intro n
            have hDoubleStop :
                stoppedProcess (stoppedProcess X σ) (fun _ ↦ (n : ENNReal)) =
                  stoppedProcess X (fun ω ↦ min (σ ω) (n : ENNReal)) := by
              calc
                _ = stoppedProcess X (fun ω ↦ min (n : ENNReal) (σ ω)) :=
                  stoppedProcess_stoppedProcess'
                _ = _ := congrArg (stoppedProcess X) (funext fun ω ↦ min_comm _ _)
            have hStoppedMart :
                Martingale (stoppedProcess X (fun ω ↦ min (σ ω) (n : ENNReal))) ℱ μ :=
              martingale_stoppedProcess_of_bounded_of_boundedStoppingTime
                (ℱ := ℱ) (X := X) hX hX_cont hbounded (hσ.min_const (n : NNReal))
                ⟨n, fun ω ↦ min_le_right _ _⟩
            have hStoppedBdd :
                IsBoundedProcess (stoppedProcess X (fun ω ↦ min (σ ω) (n : ENNReal))) :=
              isBoundedProcess_stoppedProcess hbounded
            rw [hDoubleStop]
            exact ⟨hStoppedMart, uniformIntegrable_of_boundedProcess
              (fun t ↦ (hStoppedMart.integrable t).aestronglyMeasurable) hStoppedBdd⟩⟩
  exact martingale_of_bounded_local_martingale hLocal
    (boundedInTimeAe_of_boundedProcess (isBoundedProcess_stoppedProcess hbounded))

/-- A deterministically bounded continuous martingale has its initial expectation at every finite
stopping time. -/
lemma integral_stoppedValue_eq_initial_of_bounded_martingale
    {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    (hbounded : IsBoundedProcess X)
    {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ) (hσ_fin : ∀ ω, σ ω ≠ ∞) :
    μ[stoppedValue X σ] = μ[X 0] := by
  -- Proof comment: first upgrade the stopped process `X^σ` to a genuine martingale using the
  -- bounded-stop owner from the previous lemma.
  have hStoppedMart :
      Martingale (stoppedProcess X σ) ℱ μ :=
    martingale_stoppedProcess_of_bounded
      (ℱ := ℱ) (μ := μ) (X := X) hX hX_cont hbounded hσ
  have hStoppedBdd : IsBoundedProcess (stoppedProcess X σ) :=
    isBoundedProcess_stoppedProcess hbounded
  have hUIAll : UniformIntegrable (stoppedProcess X σ) 1 μ :=
    uniformIntegrable_of_boundedProcess
      (fun t ↦ (hStoppedMart.integrable t).aestronglyMeasurable) hStoppedBdd
  have hUINat : UniformIntegrable (fun n : ℕ ↦ stoppedProcess X σ n) 1 μ :=
    hUIAll.comp (fun n : ℕ ↦ (n : NNReal))
  have hNatTendsto :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ stoppedProcess X σ n ω) atTop
        (𝓝 (stoppedValue X σ ω)) :=
    Filter.Eventually.of_forall fun ω ↦
      (tendsto_stoppedProcess_atTop_to_stoppedValue (X := X) hσ_fin ω).comp
        (tendsto_natCast_atTop_atTop (R := NNReal))
  have hIntegralTendsto :
      Tendsto (fun n : ℕ ↦ μ[stoppedProcess X σ n]) atTop (𝓝 μ[stoppedValue X σ]) :=
    tendsto_integral_of_uniformIntegrable_of_tendsto_ae
      hUINat.aestronglyMeasurable hUINat hNatTendsto
  have hIntegralEq :
      ∀ n : ℕ, μ[stoppedProcess X σ n] = μ[X 0] := by
    intro n
    -- Proof comment: every deterministic time marginal of the stopped martingale has the same
    -- expectation as its initial value.
    simpa [setIntegral_univ, stoppedProcess_nnreal_zero] using
      (hStoppedMart.setIntegral_eq (show (0 : NNReal) ≤ n from bot_le)
        (s := Set.univ) MeasurableSet.univ).symm
  have hConstTendsto :
      Tendsto (fun n : ℕ ↦ μ[stoppedProcess X σ n]) atTop (𝓝 μ[X 0]) := by
    have hSeqEq : (fun n : ℕ ↦ μ[stoppedProcess X σ n]) = fun _ ↦ μ[X 0] := by
      funext n
      exact hIntegralEq n
    simpa [hSeqEq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ μ[X 0]) atTop (𝓝 μ[X 0]))
  -- Proof comment: the integer-time expectations converge both to the terminal stopped
  -- expectation and to the constant initial expectation, so the two limits coincide.
  exact tendsto_nhds_unique hIntegralTendsto hConstTendsto

/-- A continuous martingale has its initial expectation at a deterministically bounded stopping time. -/
lemma integral_stoppedValue_eq_initial_of_bounded_stop
    {X : NNReal → Ω → ℝ} (hX : Martingale X ℱ μ)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ)
    (hσ_bdd : ∃ T : NNReal, ∀ ω, σ ω ≤ T) :
    μ[stoppedValue X σ] = μ[X 0] := by
  rcases hσ_bdd with ⟨T, hσ_bdd⟩
  have hStoppedMart :
      Martingale (stoppedProcess X σ) ℱ μ :=
    martingale_stoppedProcess_of_martingale_of_boundedStoppingTime
      (ℱ := ℱ) (μ := μ) hX hX_cont hσ ⟨T, hσ_bdd⟩
  -- Proof comment: evaluate the stopped martingale at the bounding horizon `T`, where it has
  -- already reached the terminal stopped value.
  calc
    μ[stoppedValue X σ] = μ[stoppedProcess X σ T] := by
      simp [stoppedValue_eq_stoppedProcess_of_le_const (X := X) (σ := σ) (T := T) hσ_bdd]
    _ = μ[stoppedProcess X σ 0] := by
      simpa [setIntegral_univ] using
        (hStoppedMart.setIntegral_eq (show (0 : NNReal) ≤ T from bot_le)
          (s := Set.univ) MeasurableSet.univ).symm
    _ = μ[X 0] := by simp only [stoppedProcess_nnreal_zero]

/-- Stopping a continuous local martingale at a stopping time preserves the local martingale
property. -/
lemma isLocalMartingale_stoppedProcess
    (hX : IsLocalMartingale ℱ μ M)
    (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ M t ω)
    {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ) :
    IsLocalMartingale ℱ μ (stoppedProcess M σ) := by
  obtain ⟨hAdapted, α, hα⟩ := (isLocalMartingale_iff ℱ μ M).1 hX
  obtain ⟨hαStop, hαLim, hαMart⟩ := (isLocalizingSequence_iff ℱ μ M α).1 hα
  let β : ℕ → Ω → ENNReal := fun n ω ↦ min (α n ω) (n : ENNReal)
  refine (isLocalMartingale_iff ℱ μ (stoppedProcess M σ)).2
    ⟨(hAdapted.stronglyAdapted.stoppedProcess hX_cont hσ).adapted, β,
      (isLocalizingSequence_iff ℱ μ (stoppedProcess M σ) β).2 ⟨?_, ?_, ?_⟩⟩
  · intro n
    exact (hαStop n).min_const (n : NNReal)
  · filter_upwards [hαLim] with ω hω
    refine ⟨fun a b hab ↦ min_le_min (hω.1 hab) (by exact_mod_cast hab), ?_⟩
    have hPair := hω.2.prodMk_nhds ENNReal.tendsto_nat_nhds_top
    have hMin : Continuous (fun p : ENNReal × ENNReal ↦ min p.1 p.2) :=
      continuous_fst.inf continuous_snd
    simpa only [Function.comp_def, min_self, β] using (hMin.tendsto _).comp hPair
  · intro n
    let γ : Ω → ENNReal := fun ω ↦ min (σ ω) (n : ENNReal)
    have hγ : IsStoppingTime ℱ γ := by
      exact hσ.min_const (n : NNReal)
    have hγ_le : ∀ ω, γ ω ≤ ((n : NNReal) : ENNReal) := by
      intro ω
      simpa [γ] using (min_le_right (σ ω) (n : ENNReal))
    have hMart := martingale_stoppedProcess_of_martingale_of_boundedStoppingTime
      (hαMart n).1 (continuous_stoppedProcess_of_continuous hX_cont) hγ ⟨(n : NNReal), hγ_le⟩
    have hDouble :
        stoppedProcess (stoppedProcess M σ) (β n) =
          stoppedProcess (stoppedProcess M (α n)) γ := by
      calc
        _ = stoppedProcess M (fun ω ↦ min (β n ω) (σ ω)) := stoppedProcess_stoppedProcess'
        _ = stoppedProcess M (fun ω ↦ min (γ ω) (α n ω)) := by
          apply congrArg (stoppedProcess M)
          funext ω
          change min (min (α n ω) (n : ENNReal)) (σ ω) =
            min (min (σ ω) (n : ENNReal)) (α n ω)
          rw [min_right_comm (α n ω) (n : ENNReal) (σ ω), min_comm (α n ω) (σ ω),
            min_right_comm (σ ω) (α n ω) (n : ENNReal)]
        _ = _ := stoppedProcess_stoppedProcess'.symm
    rw [hDouble]
    refine ⟨hMart, ?_⟩
    have hFixed :
        stoppedProcess (stoppedProcess (stoppedProcess M (α n)) γ)
          (fun _ ↦ ((n : NNReal) : ENNReal)) =
        stoppedProcess (stoppedProcess M (α n)) γ :=
      stoppedProcess_stoppedProcess_of_le_left hγ_le
    simpa only [hFixed] using (martingaleUniformIntegrable_stoppedProcessConstTime hMart n).2

end ProbabilityTheory
