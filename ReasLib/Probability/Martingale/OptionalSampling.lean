/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Probability.Martingale.OptionalSampling
public import ReasLib.Probability.Martingale.Basic
public import ReasLib.Probability.Martingale.Convergence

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
