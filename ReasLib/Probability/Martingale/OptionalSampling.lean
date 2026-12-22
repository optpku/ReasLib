/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.OptionalSampling
public import ReasLib.Probability.Martingale.Basic
public import ReasLib.Probability.Martingale.Convergence
public import ReasLib.MeasureTheory.Function.UniformIntegrable
import ReasLib.Probability.Martingale.DoobDecomposition
public import ReasLib.Probability.Process.Stopping
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Optional sampling in discrete time

A real martingale sampled at a bounded stopping time has its initial expectation.
For uniformly integrable martingales and supermartingales, the module proves the
conditional expectation equality and inequality at ordered finite stopping times,
respectively. Sampling along an increasing sequence of such times gives a martingale
or supermartingale for the filtration of stopping-time sigma-algebras.

The module also gives uniform integrability of the stopped martingale values and a
criterion for failure of the initial conditional expectation identity when the stopped
value is constant and strictly above the initial value.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 10.
-/

open scoped MeasureTheory ProbabilityTheory

namespace MeasureTheory.Martingale

universe u v

variable {Ω : Type u} {ι : Type v}
variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [Countable ι] [OrderBot ι]
variable {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ι m0}
variable [SigmaFiniteFiltration μ ℱ]

/-- For a real-valued martingale on a sigma-finite filtration indexed by a countable linear
order with its order topology and a least time, the expectation at a finite-valued stopping
time bounded above by a deterministic time equals the expectation at the least time. -/
public theorem integral_stoppedValue_eq_integral_bot
    {X : ι → Ω → ℝ} {τ : Ω → ι} {T : ι} (hX : Martingale X ℱ μ)
    (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : WithTop ι)) (hτ_le : ∀ ω, τ ω ≤ T) :
    μ[stoppedValue X fun ω ↦ (τ ω : WithTop ι)] = μ[X ⊥] := by
  have hτ_le' : ∀ ω, (τ ω : WithTop ι) ≤ T := fun ω ↦ WithTop.coe_le_coe.mpr (hτ_le ω)
  calc
    μ[stoppedValue X fun ω ↦ (τ ω : WithTop ι)] = μ[μ[X T | hτ.measurableSpace]] := by
      exact integral_congr_ae (hX.stoppedValue_ae_eq_condExp_of_le_const hτ hτ_le')
    _ = μ[X T] := by
      exact integral_condExp (hτ.measurableSpace_le_of_le hτ_le')
    _ = μ[X ⊥] := (MeasureTheory.martingale_expectation_eq hX bot_le).symm

end MeasureTheory.Martingale

namespace MeasureTheory.Martingale

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration ℕ mΩ}

/-- On a finite measure space, the sampled values of a real-valued uniformly integrable
martingale indexed by natural time form a uniformly integrable family over all
everywhere-finite stopping times. -/
public theorem uniformIntegrable_stoppedValue
    {X : ℕ → Ω → ℝ} (hX_mart : Martingale X ℱ μ) (hX_ui : UniformIntegrable X 1 μ) :
    UniformIntegrable
      (fun τ : {τ : Ω → ℕ∞ // IsStoppingTime ℱ τ ∧ ∀ ω, τ ω ≠ ⊤} ↦ stoppedValue X τ.1) 1 μ := by
  let Y : {τ : Ω → ℕ∞ // IsStoppingTime ℱ τ ∧ ∀ ω, τ ω ≠ ⊤} → Ω → ℝ :=
    fun τ ↦ μ[ℱ.limitProcess X μ | τ.2.1.measurableSpace]
  have hY_ui : UniformIntegrable Y 1 μ := by
    have hlimit_int : Integrable (ℱ.limitProcess X μ) μ :=
      MeasureTheory.Submartingale.integrable_limitProcess_of_uniformIntegrable hX_mart.submartingale hX_ui
    exact hlimit_int.uniformIntegrable_condExp fun τ ↦ τ.2.1.measurableSpace_le
  refine hY_ui.ae_eq ?_
  intro τ
  rcases τ with ⟨τ, hτ, hτ_fin⟩
  change ∀ᵐ ω ∂μ, μ[ℱ.limitProcess X μ | hτ.measurableSpace] ω = stoppedValue X τ ω
  let s : ℕ → Set Ω := fun n ↦ {ω | τ ω = n}
  let p : Ω → Prop := fun ω ↦
    μ[ℱ.limitProcess X μ | hτ.measurableSpace] ω = stoppedValue X τ ω
  have hs_univ : Set.univ = ⋃ n : ℕ, s n := by
    ext ω
    simp only [s, Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    rcases ENat.ne_top_iff_exists.1 (hτ_fin ω) with ⟨n, hn⟩
    exact ⟨n, by simpa using hn.symm⟩
  have hp_univ : ∀ᵐ ω ∂μ.restrict Set.univ, p ω := by
    rw [hs_univ]
    rw [ae_restrict_iUnion_iff]
    intro n
    have hcond :
        μ[ℱ.limitProcess X μ | hτ.measurableSpace] =ᵐ[μ.restrict (s n)]
          μ[ℱ.limitProcess X μ | ℱ n] :=
      condExp_stopping_time_ae_eq_restrict_eq_of_countable hτ n
    have hmart : μ[ℱ.limitProcess X μ | ℱ n] =ᵐ[μ.restrict (s n)] X n :=
      ae_restrict_of_ae (hX_mart.ae_eq_condExp_limitProcess hX_ui n).symm
    have hstop' : ∀ᵐ ω ∂μ.restrict {ω | τ ω = n}, X n ω = stoppedValue X τ ω := by
      filter_upwards [ae_restrict_mem (ℱ.le _ _ (hτ.measurableSet_eq n))] with ω hω
      simp [stoppedValue, hω]
    have hstop : ∀ᵐ ω ∂μ.restrict (s n), X n ω = stoppedValue X τ ω := by
      simpa [s] using hstop'
    filter_upwards [hcond, hmart, hstop] with ω hω₁ hω₂ hω₃
    exact (hω₁.trans hω₂).trans hω₃
  simpa [p] using hp_univ

end MeasureTheory.Martingale

namespace MeasureTheory

universe u

variable {Ω : Type u} {mΩ : MeasurableSpace Ω}
variable {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ]
variable {ℱ : Filtration ℕ mΩ}

-- Proof sketch: since `stoppedValue X τ_b` is almost surely the constant `b`, its conditional
-- expectation with respect to `ℱ 0` is also almost surely the constant `b` by `condExp_const`.
-- The strict inequality `X 0 < b` almost surely then rules out almost-sure equality between
-- `X 0` and that conditional expectation.
/-- On a nonzero finite measure space, if the stopped value of a real process is almost
everywhere equal to a constant and its initial value is almost everywhere strictly below that
constant, then the conditional expectation of the stopped value given the initial filtration
is not almost everywhere equal to the initial value. -/
public theorem not_ae_eq_condExp_stoppedValue_initial_of_ae_eq_const {X : ℕ → Ω → ℝ}
    {τ_b : Ω → ℕ∞} {b : ℝ}
    (hXτb : stoppedValue X τ_b =ᵐ[μ] fun _ ↦ b)
    (hX0_lt : ∀ᵐ ω ∂μ, X 0 ω < b) :
    ¬ (μ[stoppedValue X τ_b | ℱ 0] =ᵐ[μ] X 0) := by
  intro hEq
  have hX0_eq : X 0 =ᵐ[μ] fun _ ↦ b := hEq.symm.trans <| by
    simpa [condExp_const (ℱ.le 0) b] using
      (condExp_congr_ae hXτb :
        μ[stoppedValue X τ_b | ℱ 0] =ᵐ[μ] μ[fun _ : Ω ↦ b | ℱ 0])
  have hFalse : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hX0_eq, hX0_lt] with ω hω_eq hω_lt
    simp [hω_eq] at hω_lt
  have hμ0 : μ Set.univ = 0 := by
    simpa [ae_iff] using hFalse
  exact (Measure.measure_univ_ne_zero.2 <| NeZero.ne μ) hμ0

end MeasureTheory

namespace MeasureTheory

open ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type u} {mΩ : MeasurableSpace Ω}
variable {μ : Measure Ω}
variable {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
variable {X : ℕ → Ω → ℝ} {σ τ : Ω → ℕ}

/-- A uniformly integrable martingale stopped at a finite stopping time
is integrable. -/
public theorem Martingale.integrable_stoppedValue_of_ui
    {ρ : Ω → ℕ} (hX : Martingale X ℱ μ) (hX_UI : UniformIntegrable X 1 μ)
    (hρ : IsStoppingTime ℱ (fun ω ↦ (ρ ω : ℕ∞))) :
    Integrable (stoppedValue X (fun ω ↦ (ρ ω : ℕ∞))) μ := by
  let ρbar : Ω → ℕ∞ := fun ω ↦ (ρ ω : ℕ∞)
  let ρtrunc : ℕ → Ω → ℕ∞ := fun n ω ↦ min ((ρ ω : ℕ∞)) n
  let Z : ℕ → Ω → ℝ := fun n ω ↦ |X n ω|
  have hZ : Submartingale Z ℱ μ := hX.submartingale_abs
  obtain ⟨R, hR⟩ := hX_UI.2
  have hX_l1_bound : ∀ n, ∫ ω, |X n ω| ∂μ ≤ R := by
    intro n
    -- Convert the uniform `L¹` bound from uniform integrability into a real integral bound.
    have hRn := hR n
    rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n)] at hRn
    exact_mod_cast hRn
  have htrunc_int : ∀ n, Integrable (stoppedValue Z (ρtrunc n)) μ := by
    intro n
    -- Each truncation is a bounded stopped value of the nonnegative submartingale `|X|`.
    exact integrable_stoppedValue ℕ (hρ.min_const n) hZ.integrable fun ω ↦ min_le_right _ _
  have htrunc_nonneg : ∀ n, 0 ≤ᵐ[μ] stoppedValue Z (ρtrunc n) := by
    intro n
    -- The stopped value of the absolute-value process is pointwise nonnegative.
    exact Filter.Eventually.of_forall fun ω ↦ by
      simp [Z, ρtrunc, stoppedValue]
  have htrunc_bound : ∀ n, ∫ ω, stoppedValue Z (ρtrunc n) ω ∂μ ≤ R := by
    intro n
    have hmono :
        μ[stoppedValue Z (ρtrunc n)] ≤ μ[stoppedValue Z (fun _ ↦ (n : ℕ∞))] :=
      hZ.expected_stoppedValue_mono (hρ.min_const n) (isStoppingTime_const ℱ n)
        (fun ω ↦ min_le_right _ _) (fun _ ↦ le_rfl)
    -- Compare the bounded stopped value with the deterministic-time sample `|X n|`.
    calc
      ∫ ω, stoppedValue Z (ρtrunc n) ω ∂μ = μ[stoppedValue Z (ρtrunc n)] := rfl
      _ ≤ μ[stoppedValue Z (fun _ ↦ (n : ℕ∞))] := hmono
      _ = ∫ ω, |X n ω| ∂μ := by
            simp [Z, stoppedValue]
      _ ≤ R := hX_l1_bound n
  have hρ_ae_ne_top : ∀ᵐ ω ∂μ, ρbar ω ≠ ⊤ :=
    Filter.Eventually.of_forall fun ω ↦ by
      change ((ρ ω : ℕ∞) ≠ ⊤)
      simp
  have htrunc_meas :
      ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω)) μ := by
    intro n
    exact (htrunc_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have htrunc_tendsto :
      ∀ᵐ ω ∂μ,
        Filter.Tendsto (fun n ↦ ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω)) Filter.atTop
          (nhds (ENNReal.ofReal (stoppedValue Z ρbar ω))) := by
    -- Along each path, the truncations eventually stop at the same index as `ρ`.
    filter_upwards [stoppedValue_truncation_ae_eventuallyEq (X := Z) (μ := μ) (τ := ρbar)
      hρ_ae_ne_top] with ω hω
    have hEq :
        (fun n ↦ ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω)) =ᶠ[Filter.atTop]
          fun _ ↦ ENNReal.ofReal (stoppedValue Z ρbar ω) := by
      filter_upwards [hω] with n hn
      exact congrArg ENNReal.ofReal hn
    refine Filter.Tendsto.congr' hEq.symm ?_
    exact
      (tendsto_const_nhds :
        Filter.Tendsto (fun _ : ℕ ↦ ENNReal.ofReal (stoppedValue Z ρbar ω)) Filter.atTop
          (nhds (ENNReal.ofReal (stoppedValue Z ρbar ω))))
  have hFatou :
      ∫⁻ ω, ENNReal.ofReal (stoppedValue Z ρbar ω) ∂μ ≤
        Filter.liminf
          (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω) ∂μ) Filter.atTop := by
    -- Fatou upgrades the eventual pointwise stabilization to a finite `L¹` bound for `X_ρ`.
    calc
      ∫⁻ ω, ENNReal.ofReal (stoppedValue Z ρbar ω) ∂μ
          = ∫⁻ ω,
              Filter.liminf
                (fun n ↦ ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω)) Filter.atTop ∂μ := by
              refine lintegral_congr_ae ?_
              filter_upwards [htrunc_tendsto] with ω hω
              exact hω.liminf_eq.symm
      _ ≤ Filter.liminf
            (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω) ∂μ) Filter.atTop := by
            exact MeasureTheory.lintegral_liminf_le' htrunc_meas
  have htrunc_lintegral_bound :
      ∀ᶠ n in Filter.atTop,
        ∫⁻ ω, ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω) ∂μ ≤ ENNReal.ofReal R := by
    filter_upwards with n
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (htrunc_int n) (htrunc_nonneg n)]
    exact ENNReal.ofReal_le_ofReal (htrunc_bound n)
  have hLiminfBound :
      Filter.liminf
          (fun n ↦ ∫⁻ ω, ENNReal.ofReal (stoppedValue Z (ρtrunc n) ω) ∂μ) Filter.atTop
        ≤ ENNReal.ofReal R := by
    exact Filter.liminf_le_of_frequently_le htrunc_lintegral_bound.frequently
  have hstopped_meas :
      AEStronglyMeasurable (stoppedValue X ρbar) μ := by
    have hmeas_rel :
        Measurable[hρ.measurableSpace] (stoppedValue X ρbar) :=
      measurable_stoppedValue hX.stronglyAdapted.isStronglyProgressive_of_discrete hρ
    have hmeas : Measurable (stoppedValue X ρbar) :=
      hmeas_rel.mono hρ.measurableSpace_le le_rfl
    exact hmeas.aemeasurable.aestronglyMeasurable
  have habs_eq : (fun ω ↦ stoppedValue Z ρbar ω) = fun ω ↦ |stoppedValue X ρbar ω| := by
    ext ω
    simp [Z, stoppedValue, ρbar]
  have habs_nonneg : 0 ≤ᵐ[μ] fun ω ↦ |stoppedValue X ρbar ω| :=
    Filter.Eventually.of_forall fun ω ↦ abs_nonneg _
  have habs_lintegral_ne_top :
      ∫⁻ ω, ENNReal.ofReal (|stoppedValue X ρbar ω|) ∂μ ≠ ⊤ := by
    apply lt_top_iff_ne_top.mp
    simpa [habs_eq] using lt_of_le_of_lt (hFatou.trans hLiminfBound) ENNReal.ofReal_lt_top
  have habs_int : Integrable (fun ω ↦ |stoppedValue X ρbar ω|) μ := by
    exact
      (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
        (hstopped_meas.norm) habs_nonneg).1 habs_lintegral_ne_top
  -- Convert integrability of `|X_ρ|` back to integrability of `X_ρ`.
  have hnorm_int : Integrable (fun ω ↦ ‖stoppedValue X ρbar ω‖) μ := by
    simpa [Real.norm_eq_abs] using habs_int
  simpa [ρbar] using (integrable_norm_iff hstopped_meas).1 hnorm_int

/-- Bounded optional sampling on the truncated test set
`s ∩ {σ ≤ n}` gives the textbook identity for `τ ∧ n` and `σ`. -/
private theorem setIntegral_truncatedStops_eq
    (hX : Martingale X ℱ μ) (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : ℕ∞))) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞)))
    (hστ : σ ≤ τ) {s : Set Ω} (hs : MeasurableSet[hσ.measurableSpace] s) (n : ℕ) :
    ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ n}, stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) n) ω ∂μ
      = ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ n}, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂μ := by
  let σn : Ω → ℕ∞ := fun ω ↦ min ((σ ω : ℕ∞)) n
  let τn : Ω → ℕ∞ := fun ω ↦ min ((τ ω : ℕ∞)) n
  let t : Set Ω := s ∩ {ω | (σ ω : ℕ∞) ≤ n}
  have hσn : IsStoppingTime ℱ σn := hσ.min_const n
  have hτn : IsStoppingTime ℱ τn := hτ.min_const n
  have hσn_le_τn : σn ≤ τn := by
    intro ω
    exact min_le_min (show ((σ ω : ℕ∞) ≤ (τ ω : ℕ∞)) by exact_mod_cast hστ ω) le_rfl
  have ht_hσ : MeasurableSet[hσ.measurableSpace] t := by
    change MeasurableSet[hσ.measurableSpace] (s ∩ {ω | (σ ω : ℕ∞) ≤ n})
    exact hs.inter (hσ.measurableSet_le' n)
  have ht_hσn : MeasurableSet[hσn.measurableSpace] t := by
    change MeasurableSet[hσn.measurableSpace] (s ∩ {ω | (σ ω : ℕ∞) ≤ n})
    exact (hσ.measurableSet_inter_le_const_iff s n).1 ht_hσ
  have ht_meas : MeasurableSet t := hσn.measurableSpace_le _ ht_hσn
  let : SigmaFinite (μ.trim hσn.measurableSpace_le) := hσn.sigmaFinite_stopping_time
  have hτn_int : Integrable (stoppedValue X τn) μ := by
    exact integrable_stoppedValue ℕ hτn hX.integrable fun ω ↦ min_le_right _ _
  have hbounded :
      μ[stoppedValue X τn | hσn.measurableSpace] =ᵐ[μ] stoppedValue X σn :=
    (hX.stoppedValue_ae_eq_condExp_of_le hτn hσn hσn_le_τn
      (fun ω ↦ min_le_right _ _)).symm
  calc
    ∫ ω in t, stoppedValue X τn ω ∂μ =
        ∫ ω in t, μ[stoppedValue X τn | hσn.measurableSpace] ω ∂μ := by
          symm
          exact MeasureTheory.setIntegral_condExp hσn.measurableSpace_le hτn_int ht_hσn
    _ = ∫ ω in t, stoppedValue X σn ω ∂μ := by
          refine MeasureTheory.setIntegral_congr_ae ht_meas ?_
          filter_upwards [hbounded] with ω hω _
          exact hω
    _ = ∫ ω in t, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂μ := by
          refine MeasureTheory.setIntegral_congr_fun ht_meas ?_
          intro ω hω
          have hω_mem : ω ∈ {x | (σ x : ℕ∞) ≤ n} := by
            simpa [t] using hω.2
          exact (stoppedValue_min_const_eqOn_le_const n) hω_mem

/-- The bounded truncation `τ ∧ n` splits the stopped value into the
already-stopped part on `{τ ≤ n}` and the deterministic-time sample on `{n < τ}`. -/
private theorem stoppedValue_min_const_eq_indicator_add (n : ℕ) :
    stoppedValue X (fun ω ↦ min ((τ ω : ℕ∞)) (n : ℕ∞))
      =
    {ω | (τ ω : ℕ∞) ≤ (n : ℕ∞)}.indicator (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)))
      + {ω | (n : ℕ∞) < (τ ω : ℕ∞)}.indicator (X n) := by
  ext ω
  by_cases hτn : τ ω ≤ n
  · -- Once `τ ω ≤ n`, the truncation has already reached the terminal stopped value.
    have hτn' : (τ ω : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hτn
    have hmin : min ((τ ω : ℕ∞)) (n : ℕ∞) = (τ ω : ℕ∞) := min_eq_left hτn'
    have hidx : (min ((τ ω : ℕ∞)) (n : ℕ∞)).untopA = τ ω := by
      rw [hmin]
      simp
    simp [hτn]
    change X (min ((τ ω : ℕ∞)) (n : ℕ∞)).untopA ω = X ((τ ω : ℕ∞).untopA) ω
    simpa using congrArg (fun k ↦ X k ω) hidx
  · -- Before the stopping time, the truncation is exactly the deterministic index `n`.
    have hnτ : n < τ ω := lt_of_not_ge hτn
    have hnτ' : (n : ℕ∞) < (τ ω : ℕ∞) := by exact_mod_cast hnτ
    have hmin : min ((τ ω : ℕ∞)) (n : ℕ∞) = (n : ℕ∞) := min_eq_right (le_of_lt hnτ')
    have hidx : (min ((τ ω : ℕ∞)) (n : ℕ∞)).untopA = n := by
      rw [hmin]
      simp
    simp [hτn, hnτ]
    change X (min ((τ ω : ℕ∞)) (n : ℕ∞)).untopA ω = X n ω
    simpa using congrArg (fun k ↦ X k ω) hidx

/-- The bounded truncation family `n ↦ X_{τ ∧ n}` is uniformly
integrable whenever `X` is a uniformly integrable martingale and `τ` is finite. -/
public theorem Martingale.uniformIntegrable_stoppedValue_truncations
    (hX : Martingale X ℱ μ) (hX_UI : UniformIntegrable X 1 μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) :
    UniformIntegrable (fun n : ℕ ↦ stoppedValue X (fun ω ↦ min ((τ ω : ℕ∞)) (n : ℕ∞))) 1 μ := by
  have hτ_int : Integrable (stoppedValue X (fun ω ↦ (τ ω : ℕ∞))) μ :=
    Martingale.integrable_stoppedValue_of_ui hX hX_UI hτ
  have hτ_meas :
      ∀ n : ℕ, MeasurableSet {ω | (τ ω : ℕ∞) ≤ (n : ℕ∞)} := by
    intro n
    exact hτ.measurableSpace_le _ (hτ.measurableSet_le' n)
  have hconst_UI : UniformIntegrable (fun _ : ℕ ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞))) 1 μ :=
    uniformIntegrable_const le_rfl (by simp) (memLp_one_iff_integrable.2 hτ_int)
  have hleft_UI :
      UniformIntegrable
        (fun n : ℕ ↦ {ω | (τ ω : ℕ∞) ≤ (n : ℕ∞)}.indicator (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)))) 1 μ :=
    UniformIntegrable.indicator_family hconst_UI hτ_meas
  have hright_UI :
      UniformIntegrable (fun n : ℕ ↦ {ω | (n : ℕ∞) < (τ ω : ℕ∞)}.indicator (X n)) 1 μ :=
    UniformIntegrable.indicator_family hX_UI fun n ↦ by
      simpa [Set.compl_ofPred, not_le] using (hτ_meas n).compl
  -- Rewrite the truncation into the indicator split and combine the two UI pieces.
  convert hleft_UI.add hright_UI le_rfl using 1
  ext n ω
  exact congrFun (stoppedValue_min_const_eq_indicator_add (X := X) (τ := τ) n) ω

/-- For a uniformly integrable martingale sampled at finite stopping times `σ ≤ τ`,
the two sampled values have equal integrals on every finite-measure set in the stopping-time
σ-algebra at `σ`. -/
public theorem Martingale.setIntegral_stoppedValue_eq_of_ui
    (hX : Martingale X ℱ μ) (hX_UI : UniformIntegrable X 1 μ)
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : ℕ∞))) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hστ : σ ≤ τ)
    {s : Set Ω} (hs : MeasurableSet[hσ.measurableSpace] s) (_hμs : μ s < ⊤) :
    ∫ ω in s, stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω ∂μ = ∫ ω in s, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂μ := by
  -- Pass the bounded optional-sampling identity to the limit on finite `𝓕_σ`-test sets.
  let L : ℕ → Ω → ℝ :=
    fun n ↦ {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}.indicator
      (stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞)))
  let R : ℕ → Ω → ℝ :=
    fun n ↦ {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}.indicator (stoppedValue X (fun ω ↦ (σ ω : ℕ∞)))
  have hτ_int : Integrable (stoppedValue X (fun ω ↦ (τ ω : ℕ∞))) μ :=
    Martingale.integrable_stoppedValue_of_ui hX hX_UI hτ
  have hσ_int : Integrable (stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) μ :=
    Martingale.integrable_stoppedValue_of_ui hX hX_UI hσ
  have hσ_meas :
      ∀ n : ℕ, MeasurableSet {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)} := by
    intro n
    exact hσ.measurableSpace_le _ (hσ.measurableSet_le' n)
  have htrunc_UI :
      UniformIntegrable (fun n : ℕ ↦ stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞))) 1 μ :=
    Martingale.uniformIntegrable_stoppedValue_truncations hX hX_UI hτ
  have hL_UI : UniformIntegrable L 1 μ :=
    UniformIntegrable.indicator_family htrunc_UI hσ_meas
  have hσ_const_UI : UniformIntegrable (fun _ : ℕ ↦ stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) 1 μ :=
    uniformIntegrable_const le_rfl (by simp) (memLp_one_iff_integrable.2 hσ_int)
  have hR_UI : UniformIntegrable R 1 μ :=
    UniformIntegrable.indicator_family hσ_const_UI hσ_meas
  have htrunc_int :
      ∀ n : ℕ, Integrable (stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞))) μ := by
    intro n
    -- Each truncated stopped value is bounded by the deterministic time `n`.
    exact integrable_stoppedValue ℕ (hτ.min_const n) hX.integrable fun ω ↦ min_le_right _ _
  have hL_int : ∀ n, Integrable (L n) μ := by
    intro n
    -- Restricting an integrable truncation to `{σ ≤ n}` preserves integrability.
    exact (htrunc_int n).indicator (hσ_meas n)
  have hR_int : ∀ n, Integrable (R n) μ := by
    intro n
    -- The right family is the same stopped value, cut down by the same finite-time test set.
    exact hσ_int.indicator (hσ_meas n)
  have htrunc_eq :
      ∀ n : ℕ,
        ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ n},
            stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) n) ω ∂μ
          =
        ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ n}, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂μ := by
    intro n
    exact setIntegral_truncatedStops_eq hX hσ hτ hστ hs n
  have hσ_eventually_ae :
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in Filter.atTop, ((σ ω : ℕ∞) ≤ (n : ℕ∞)) :=
    Filter.Eventually.of_forall fun ω ↦ by
      exact Filter.eventually_atTop.2 ⟨σ ω, fun n hn ↦ by exact_mod_cast hn⟩
  have hτ_ae_ne_top : ∀ᵐ ω ∂μ, (τ ω : ℕ∞) ≠ ⊤ :=
    Filter.Eventually.of_forall fun ω ↦ by simp
  have hL_tendsto :
      ∀ᵐ ω ∂(μ.restrict s),
        Filter.Tendsto (fun n ↦ L n ω) Filter.atTop (nhds (stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω)) := by
    have hτ_trunc :
        ∀ᵐ ω ∂μ,
          ∀ᶠ n : ℕ in Filter.atTop,
            stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞)) ω = stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω :=
      stoppedValue_truncation_ae_eventuallyEq (X := X) (μ := μ) (τ := (fun ω ↦ (τ ω : ℕ∞))) hτ_ae_ne_top
    refine ae_restrict_of_ae ?_
    filter_upwards [hτ_trunc, hσ_eventually_ae] with ω hτω hσω
    have hEq : (fun n ↦ L n ω) =ᶠ[Filter.atTop] fun _ ↦ stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω := by
      filter_upwards [hτω, hσω] with n hnτ hnσ
      have hmem : ω ∈ {x | (σ x : ℕ∞) ≤ (n : ℕ∞)} := by simpa using hnσ
      change
        {x | (σ x : ℕ∞) ≤ (n : ℕ∞)}.indicator
            (stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞))) ω
          =
        stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω
      rw [Set.indicator_of_mem hmem]
      exact hnτ
    exact Filter.Tendsto.congr' hEq.symm tendsto_const_nhds
  have hR_tendsto :
      ∀ᵐ ω ∂(μ.restrict s),
        Filter.Tendsto (fun n ↦ R n ω) Filter.atTop (nhds (stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hσ_eventually_ae] with ω hσω
    have hEq : (fun n ↦ R n ω) =ᶠ[Filter.atTop] fun _ ↦ stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω := by
      filter_upwards [hσω] with n hnσ
      have hmem : ω ∈ {x | (σ x : ℕ∞) ≤ (n : ℕ∞)} := by simpa using hnσ
      change {x | (σ x : ℕ∞) ≤ (n : ℕ∞)}.indicator (stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) ω = stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω
      rw [Set.indicator_of_mem hmem]
    exact Filter.Tendsto.congr' hEq.symm tendsto_const_nhds
  have hL_integral :
      ∀ n : ℕ,
        ∫ ω, L n ω ∂(μ.restrict s)
          =
        ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ n},
            stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) n) ω ∂μ := by
    intro n
    -- Rewrite the restricted integral of the indicator family back to the original set integral.
    change
      ∫ ω,
          {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}.indicator
            (stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞))) ω ∂(μ.restrict s)
        =
      ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)},
          stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞)) ω ∂μ
    rw [MeasureTheory.integral_indicator (μ := μ.restrict s)
      (f := stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞)))
      (s := {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}) (hσ_meas n)]
    change
      ∫ ω, stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞)) ω ∂
          ((μ.restrict s).restrict {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)})
        =
      ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)},
          stoppedValue X (fun x ↦ min ((τ x : ℕ∞)) (n : ℕ∞)) ω ∂μ
    rw [Measure.restrict_restrict (hσ_meas n), Set.inter_comm]
  have hR_integral :
      ∀ n : ℕ,
        ∫ ω, R n ω ∂(μ.restrict s)
          =
        ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ n}, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂μ := by
    intro n
    -- The same transport identifies the right restricted integrals with the original test-set
    -- integrals of `X_σ`.
    change
      ∫ ω, {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}.indicator (stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) ω ∂(μ.restrict s)
        =
      ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂μ
    rw [MeasureTheory.integral_indicator (μ := μ.restrict s)
      (f := stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) (s := {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}) (hσ_meas n)]
    change
      ∫ ω, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂((μ.restrict s).restrict {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)})
        =
      ∫ ω in s ∩ {ω | (σ ω : ℕ∞) ≤ (n : ℕ∞)}, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂μ
    rw [Measure.restrict_restrict (hσ_meas n), Set.inter_comm]
  have hL_limit :
      Filter.Tendsto (fun n ↦ ∫ ω, L n ω ∂(μ.restrict s)) Filter.atTop
        (nhds (∫ ω, stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω ∂(μ.restrict s))) :=
    tendsto_setIntegral_of_uniformIntegrable _hμs hL_UI hL_int hτ_int hL_tendsto
  have hR_limit :
      Filter.Tendsto (fun n ↦ ∫ ω, R n ω ∂(μ.restrict s)) Filter.atTop
        (nhds (∫ ω, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂(μ.restrict s))) :=
    tendsto_setIntegral_of_uniformIntegrable _hμs hR_UI hR_int hσ_int hR_tendsto
  have hR_limit_on_L :
      Filter.Tendsto (fun n ↦ ∫ ω, L n ω ∂(μ.restrict s)) Filter.atTop
        (nhds (∫ ω, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂(μ.restrict s))) := by
    -- Transport the truncated bounded identity to the restricted measure side before taking
    -- limits.
    refine hR_limit.congr' ?_
    filter_upwards with n
    rw [hL_integral n, hR_integral n, htrunc_eq n]
  have hrestrict_eq :
      ∫ ω, stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω ∂(μ.restrict s)
        =
      ∫ ω, stoppedValue X (fun x ↦ (σ x : ℕ∞)) ω ∂(μ.restrict s) :=
    tendsto_nhds_unique hL_limit hR_limit_on_L
  -- Convert the restricted-integral identity back to the textbook set-integral identity.
  simpa using hrestrict_eq

/-- An absolute domination for every deterministic time propagates to
every finite stopped value. -/
private theorem stoppedValue_abs_ae_le_of_abs_ae_le_all
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {ρ : Ω → ℕ}
    (hdom : ∀ n, |f n| ≤ᵐ[μ] g) :
    |stoppedValue f (fun ω ↦ (ρ ω : ℕ∞))| ≤ᵐ[μ] g := by
  -- Evaluate the pointwise family domination at the selected stopping index.
  filter_upwards [ae_all_iff.2 hdom] with ω hω
  simpa [stoppedValue] using hω (ρ ω)

/-- If `σ ≤ τ` are finite stopping times, then the predictable part of a
supermartingale sampled at `τ` is almost surely bounded above by the same predictable part sampled
at `σ`. -/
private theorem stoppedValue_predictablePart_ae_le_of_finite
    (hX : Supermartingale X ℱ μ) (hστ : σ ≤ τ) :
    stoppedValue (predictablePart X ℱ μ) (fun ω ↦ (τ ω : ℕ∞)) ≤ᵐ[μ] stoppedValue (predictablePart X ℱ μ) (fun ω ↦ (σ ω : ℕ∞)) := by
  -- The finite-time coercion removes all `⊤` cases, so the deterministic-time antitonicity of
  -- the predictable part can be applied pathwise at the selected indices.
  filter_upwards [supermartingale_ae_antitone_predictablePart hX] with
    ω hω
  simpa [stoppedValue] using hω (hστ ω)

-- Proof sketch: apply the bounded optional sampling identity to the truncations `σ ∧ n` and
-- `τ ∧ n`, use uniform integrability to upgrade convergence in measure of the stopped values to
-- convergence in `L¹`, and then pass the conditional expectations to the limit.
/-- If `X` is a uniformly integrable martingale and `σ ≤ τ` are finite
stopping times, then `stoppedValue X τ` is integrable and its conditional expectation with respect
to `𝓕_σ` agrees almost surely with `stoppedValue X σ`. -/
public theorem Martingale.condExp_stoppedValue_eq_of_ui
    (hX : Martingale X ℱ μ) (hX_UI : UniformIntegrable X 1 μ)
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : ℕ∞))) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hστ : σ ≤ τ) :
    Integrable (stoppedValue X (fun ω ↦ (τ ω : ℕ∞))) μ ∧
      μ[stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace] =ᵐ[μ] stoppedValue X (fun ω ↦ (σ ω : ℕ∞)) := by
  have hτ_int : Integrable (stoppedValue X (fun ω ↦ (τ ω : ℕ∞))) μ :=
    Martingale.integrable_stoppedValue_of_ui hX hX_UI hτ
  have hσ_int : Integrable (stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) μ :=
    Martingale.integrable_stoppedValue_of_ui hX hX_UI hσ
  have hσ_meas :
      AEStronglyMeasurable[hσ.measurableSpace] (stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) μ := by
    have hmeas :
        Measurable[hσ.measurableSpace] (stoppedValue X (fun ω ↦ (σ ω : ℕ∞))) :=
      measurable_stoppedValue hX.stronglyAdapted.isStronglyProgressive_of_discrete hσ
    exact hmeas.stronglyMeasurable.aestronglyMeasurable
  let : SigmaFinite (μ.trim hσ.measurableSpace_le) := hσ.sigmaFinite_stopping_time
  -- Identify the conditional expectation by uniqueness on finite-measure test sets.
  refine ⟨hτ_int, ?_⟩
  exact
    (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hσ.measurableSpace_le hτ_int
      (fun s hs hμs ↦ hσ_int.integrableOn)
      (fun s hs hμs ↦ (Martingale.setIntegral_stoppedValue_eq_of_ui hX hX_UI hσ hτ hστ hs hμs).symm)
      hσ_meas).symm

-- Proof sketch: write the uniformly integrable supermartingale as the sum of its martingale part
-- and its decreasing predictable part, apply the martingale optional sampling identity to the
-- martingale part, and use monotonicity of the predictable part and of conditional expectation to
-- obtain the inequality.
/-- If `X` is a uniformly integrable supermartingale and `σ ≤ τ` are finite
stopping times, then `stoppedValue X τ` is integrable and its conditional expectation with respect
to `𝓕_σ` is almost surely bounded above by `stoppedValue X σ`. -/
public theorem Supermartingale.condExp_stoppedValue_le_of_ui
    (hX : Supermartingale X ℱ μ) (hX_UI : UniformIntegrable X 1 μ)
    (hσ : IsStoppingTime ℱ (fun ω ↦ (σ ω : ℕ∞))) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hστ : σ ≤ τ) :
    Integrable (stoppedValue X (fun ω ↦ (τ ω : ℕ∞))) μ ∧
      μ[stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue X (fun ω ↦ (σ ω : ℕ∞)) := by
  let M := martingalePart X ℱ μ
  let A := predictablePart X ℱ μ
  have hAadp : StronglyAdapted ℱ A := by
    simpa [A] using (stronglyAdapted_predictablePart' : StronglyAdapted ℱ A)
  have hM : Martingale M ℱ μ := martingale_martingalePart hX.stronglyAdapted hX.integrable
  have hM_UI : UniformIntegrable M 1 μ :=
    Supermartingale.uniformIntegrable_martingalePart hX hX_UI
  have hM_stop :
      Integrable (stoppedValue M (fun ω ↦ (τ ω : ℕ∞))) μ ∧
        μ[stoppedValue M (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace] =ᵐ[μ] stoppedValue M (fun ω ↦ (σ ω : ℕ∞)) :=
    Martingale.condExp_stoppedValue_eq_of_ui hM hM_UI hσ hτ hστ
  obtain ⟨g, hg_int, hg_dom⟩ :=
    Supermartingale.exists_integrable_bound_predictablePart hX hX_UI
  have hAτ_dom : |stoppedValue A (fun ω ↦ (τ ω : ℕ∞))| ≤ᵐ[μ] g :=
    stoppedValue_abs_ae_le_of_abs_ae_le_all hg_dom
  have hAσ_dom : |stoppedValue A (fun ω ↦ (σ ω : ℕ∞))| ≤ᵐ[μ] g :=
    stoppedValue_abs_ae_le_of_abs_ae_le_all hg_dom
  have hAτ_meas : AEStronglyMeasurable (stoppedValue A (fun ω ↦ (τ ω : ℕ∞))) μ := by
    have hAτ_measurable_rel : Measurable[hτ.measurableSpace] (stoppedValue A (fun ω ↦ (τ ω : ℕ∞))) :=
      measurable_stoppedValue hAadp.isStronglyProgressive_of_discrete hτ
    have hAτ_measurable : Measurable (stoppedValue A (fun ω ↦ (τ ω : ℕ∞))) :=
      hAτ_measurable_rel.mono hτ.measurableSpace_le le_rfl
    exact hAτ_measurable.aemeasurable.aestronglyMeasurable
  have hAσ_meas : AEStronglyMeasurable (stoppedValue A (fun ω ↦ (σ ω : ℕ∞))) μ := by
    have hAσ_measurable_rel : Measurable[hσ.measurableSpace] (stoppedValue A (fun ω ↦ (σ ω : ℕ∞))) :=
      measurable_stoppedValue hAadp.isStronglyProgressive_of_discrete hσ
    have hAσ_measurable : Measurable (stoppedValue A (fun ω ↦ (σ ω : ℕ∞))) :=
      hAσ_measurable_rel.mono hσ.measurableSpace_le le_rfl
    exact hAσ_measurable.aemeasurable.aestronglyMeasurable
  have hAτ_int : Integrable (stoppedValue A (fun ω ↦ (τ ω : ℕ∞))) μ := by
    -- The predictable stopped value inherits integrability from the same global envelope.
    refine hg_int.mono' hAτ_meas ?_
    filter_upwards [hAτ_dom] with ω hω
    exact hω
  have hAσ_int : Integrable (stoppedValue A (fun ω ↦ (σ ω : ℕ∞))) μ := by
    -- The earlier stopped predictable part is controlled by the same envelope.
    refine hg_int.mono' hAσ_meas ?_
    filter_upwards [hAσ_dom] with ω hω
    exact hω
  let : SigmaFinite (μ.trim hσ.measurableSpace_le) := hσ.sigmaFinite_stopping_time
  have hA_stop :
      μ[stoppedValue A (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace] ≤ᵐ[μ] stoppedValue A (fun ω ↦ (σ ω : ℕ∞)) := by
    have hmono :
        μ[stoppedValue A (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace] ≤ᵐ[μ]
          μ[stoppedValue A (fun ω ↦ (σ ω : ℕ∞)) | hσ.measurableSpace] :=
      condExp_mono hAτ_int hAσ_int
        (stoppedValue_predictablePart_ae_le_of_finite hX hστ)
    have hmeas :
        μ[stoppedValue A (fun ω ↦ (σ ω : ℕ∞)) | hσ.measurableSpace] = stoppedValue A (fun ω ↦ (σ ω : ℕ∞)) := by
      refine condExp_of_stronglyMeasurable hσ.measurableSpace_le ?_ hAσ_int
      exact (measurable_stoppedValue hAadp.isStronglyProgressive_of_discrete hσ).stronglyMeasurable
    filter_upwards [hmono] with ω hω
    simpa [hmeas] using hω
  have hMA : M + A = X := by
    simpa [M, A] using martingalePart_add_predictablePart ℱ μ X
  have hτ_split : stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) = stoppedValue M (fun ω ↦ (τ ω : ℕ∞)) + stoppedValue A (fun ω ↦ (τ ω : ℕ∞)) := by
    -- Split the stopped value through the Doob decomposition pointwise at the selected index.
    ext ω
    simpa [stoppedValue, Pi.add_apply] using
      (congrFun (congrFun hMA ((τ ω : ℕ∞).untopA)) ω).symm
  have hσ_split : stoppedValue X (fun ω ↦ (σ ω : ℕ∞)) = stoppedValue M (fun ω ↦ (σ ω : ℕ∞)) + stoppedValue A (fun ω ↦ (σ ω : ℕ∞)) := by
    -- The same pointwise splitting applies at the earlier stopping time.
    ext ω
    simpa [stoppedValue, Pi.add_apply] using
      (congrFun (congrFun hMA ((σ ω : ℕ∞).untopA)) ω).symm
  have hτ_sum_int : Integrable (stoppedValue M (fun ω ↦ (τ ω : ℕ∞)) + stoppedValue A (fun ω ↦ (τ ω : ℕ∞))) μ := hM_stop.1.add hAτ_int
  -- Compare the martingale and predictable parts separately under conditional expectation.
  refine ⟨hτ_sum_int.congr (Filter.EventuallyEq.of_eq hτ_split).symm, ?_⟩
  calc
    μ[stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace]
        =ᵐ[μ] μ[stoppedValue M (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace] +
            μ[stoppedValue A (fun ω ↦ (τ ω : ℕ∞)) | hσ.measurableSpace] := by
          exact (condExp_congr_ae (Filter.EventuallyEq.of_eq hτ_split)).trans
            (condExp_add hM_stop.1 hAτ_int hσ.measurableSpace)
    _ ≤ᵐ[μ] stoppedValue M (fun ω ↦ (σ ω : ℕ∞)) + stoppedValue A (fun ω ↦ (σ ω : ℕ∞)) := by
      filter_upwards [hM_stop.2, hA_stop] with ω hωM hωA
      exact add_le_add (by simp [hωM]) hωA
    _ =ᵐ[μ] stoppedValue X (fun ω ↦ (σ ω : ℕ∞)) := Filter.EventuallyEq.of_eq hσ_split.symm

/-- Sampling a uniformly integrable real-valued martingale on a sigma-finite filtration
along an increasing sequence of finite stopping times yields a martingale with respect to
the filtration formed by the corresponding stopping-time σ-algebras. -/
public theorem Martingale.stoppedValue_of_ui_finite {τ : ℕ → Ω → ℕ} {X : ℕ → Ω → ℝ}
    (hτ : ∀ n, IsStoppingTime ℱ (fun ω ↦ (τ n ω : ℕ∞))) (hmono : Monotone τ)
    (hX : Martingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Martingale (fun n ↦ stoppedValue X (fun ω ↦ (τ n ω : ℕ∞)))
      (ℱ.ofStoppingTimes (fun i ω ↦ (τ i ω : ℕ∞)) hτ
        (fun {_ _} hij ω ↦ ENat.natCast_le_natCast.mpr (hmono hij ω))) μ := by
  refine ⟨hX.stronglyAdapted.stoppedValue_of_monotone hτ
    (fun {_ _} hij ω ↦ ENat.natCast_le_natCast.mpr (hmono hij ω)), ?_⟩
  intro m n hmn
  exact (hX.condExp_stoppedValue_eq_of_ui hUI (hτ m) (hτ n) (hmono hmn)).2

/-- Sampling a uniformly integrable real-valued supermartingale on a sigma-finite filtration
along an increasing sequence of finite stopping times yields a supermartingale with respect to
the filtration formed by the corresponding stopping-time σ-algebras. -/
public theorem Supermartingale.stoppedValue_of_ui_finite {τ : ℕ → Ω → ℕ} {X : ℕ → Ω → ℝ}
    (hτ : ∀ n, IsStoppingTime ℱ (fun ω ↦ (τ n ω : ℕ∞))) (hmono : Monotone τ)
    (hX : Supermartingale X ℱ μ) (hUI : UniformIntegrable X 1 μ) :
    Supermartingale (fun n ↦ stoppedValue X (fun ω ↦ (τ n ω : ℕ∞)))
      (ℱ.ofStoppingTimes (fun i ω ↦ (τ i ω : ℕ∞)) hτ
        (fun {_ _} hij ω ↦ ENat.natCast_le_natCast.mpr (hmono hij ω))) μ := by
  refine ⟨hX.stronglyAdapted.stoppedValue_of_monotone hτ
    (fun {_ _} hij ω ↦ ENat.natCast_le_natCast.mpr (hmono hij ω)), ?_, ?_⟩
  · intro m n hmn
    exact (hX.condExp_stoppedValue_le_of_ui hUI (hτ m) (hτ n) (hmono hmn)).2
  · intro n
    exact (hX.condExp_stoppedValue_le_of_ui hUI (hτ n) (hτ n) le_rfl).1

end MeasureTheory
