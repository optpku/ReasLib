/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Martingale.SquareVariation
public import ReasLib.Probability.Martingale.OptionalStopping
public import ReasLib.MeasureTheory.Function.LpConvergence
import all ReasLib.MeasureTheory.Function.L2
public import Mathlib.Probability.Process.HittingTime
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Square variation at stopping times

The first time the next value of predictable square variation reaches a
threshold is a stopping time. Stopping there keeps square variation at or
below the threshold at every deterministic horizon.

For a martingale with square-integrable stages, the expected square of the
increment between ordered bounded stops equals the expected increase in
predictable square variation. At a finite stop with integrable square
variation, the centered bounded truncations converge in `L²`. This gives the
stopped second-moment identity and preservation of the initial expectation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 10 and 11.
-/

public section

open Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

open MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
variable {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- The first index `n` at which the square variation at time `n + 1` reaches the natural
threshold `K`. The search starts at zero and returns `⊤` if the threshold is never reached. -/
@[expose]
noncomputable def squareVariationHit (K : ℕ) : Ω → ℕ∞ :=
  hittingAfter (fun n ω ↦ ⟨X⟩[ℱ, μ] (n + 1) ω) (Set.Ici (K : ℝ)) 0

/-- The first threshold hit of the shifted square variation is a stopping time for `ℱ`. -/
theorem isStoppingTime_squareVariationHit (K : ℕ) :
    IsStoppingTime ℱ (squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K) := by
  have hadapt : Adapted ℱ (fun n ω ↦ ⟨X⟩[ℱ, μ] (n + 1) ω) := by
    intro n
    exact ((squareVariation_predictable (X := X) (ℱ := ℱ) (μ := μ)).measurable_add_one n).measurable
  simpa [squareVariationHit] using
    hadapt.isStoppingTime_hittingAfter (s := Set.Ici (K : ℝ)) measurableSet_Ici

/-- At each deterministic horizon the square variation stopped at its shifted threshold
time is bounded pointwise by that threshold. -/
theorem stoppedSquareVariation_le_threshold (K n : ℕ) :
    ∀ ω, stoppedProcess (⟨X⟩[ℱ, μ])
      (squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K) n ω ≤ K := by
  intro ω
  let τK := squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K
  let m := truncateStoppingTimeToNat τK n ω
  have hEval :
      stoppedProcess (⟨X⟩[ℱ, μ]) τK n ω = ⟨X⟩[ℱ, μ] m ω := by
    rw [← stoppedValue_truncateStoppingTimeToNat_eq_stoppedProcess]
    exact congrFun (stoppedValue_coe_eq_eval (⟨X⟩[ℱ, μ]) (truncateStoppingTimeToNat τK n)) ω
  cases hm : m with
  | zero =>
      -- Proof comment: the square variation starts from `0`, so the zero truncation is trivial.
      rw [hEval, hm, predictablePart_zero]
      positivity
  | succ k =>
      have hcast :
          ((Nat.succ k : ℕ) : ℕ∞) = min (n : ℕ∞) (τK ω) := by
        simpa [m, hm] using
          congrFun (coe_truncateStoppingTimeToNat_eq_min (τ := τK) n) ω
      have hk_lt_min : (k : ℕ∞) < min (n : ℕ∞) (τK ω) := by
        rw [← hcast]
        exact_mod_cast Nat.lt_succ_self k
      have hk_lt_tau : (k : ℕ∞) < τK ω :=
        lt_of_lt_of_le hk_lt_min (min_le_right (n : ℕ∞) (τK ω))
      have hNotMem :
          ⟨X⟩[ℱ, μ] (k + 1) ω ∉ Set.Ici (K : ℝ) := by
        -- Proof comment: if the process had already reached `K` at time `k + 1`, then the hit
        -- would have occurred no later than `k`.
        simpa [squareVariationHit, Set.mem_Ici] using
          (notMem_of_lt_hittingAfter
            (u := fun j ω ↦ ⟨X⟩[ℱ, μ] (j + 1) ω)
            (s := Set.Ici (K : ℝ)) (n := 0) (ω := ω) hk_lt_tau (by simp))
      have hlt : ⟨X⟩[ℱ, μ] (k + 1) ω < K := by
        simpa [Set.mem_Ici, not_le] using hNotMem
      rw [hEval, hm]
      exact le_of_lt hlt

/-- If every squared slice of a real process is integrable, the square variation
of the stopped process agrees almost surely at each time with the stopped square variation. -/
lemma squareVariation_stoppedProcess_ae_eq [SigmaFiniteFiltration μ ℱ]
    (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (τ : Ω → ℕ∞) (hτ : IsStoppingTime ℱ τ) :
    ∀ n, ⟨stoppedProcess X τ⟩[ℱ, μ] n =ᵐ[μ]
      stoppedProcess (⟨X⟩[ℱ, μ]) τ n := by
  intro n
  change predictablePart (stoppedProcess (fun n ω ↦ (X n ω) ^ 2) τ) ℱ μ n =ᵐ[μ]
    stoppedProcess (predictablePart (fun n ω ↦ (X n ω) ^ 2) ℱ μ) τ n
  exact predictablePart_stoppedProcess_ae_eq (μ := μ) (ℱ := ℱ) hXsq τ hτ n

end ProbabilityTheory

namespace MeasureTheory.Martingale

set_option backward.isDefEq.respectTransparency false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
variable {X : ℕ → Ω → ℝ} {τ : Ω → ℕ}

/-- The bounded truncation `τ ∧ n` of the finite stopping time `τ`. -/
private noncomputable def truncatedStoppingTime (τ : Ω → ℕ) (n : ℕ) : Ω → ℕ∞ :=
  fun ω ↦ min (τ ω : ℕ∞) n

/-- Stopping at the bounded truncation `τ ∧ n` is ordinary
evaluation at the deterministic index `min (τ ω) n`. -/
private lemma stoppedValue_truncated_eq_eval {β : Type*} (u : ℕ → Ω → β) (n : ℕ) :
    stoppedValue u (truncatedStoppingTime τ n) = fun ω ↦ u (min (τ ω) n) ω := by
  -- Route correction: normalize finite stopped values through the canonical finite-time API
  -- instead of unfolding `WithTop.untopA` by hand in every proof.
  have htime : truncatedStoppingTime τ n = fun ω ↦ (↑(min (τ ω) n) : ℕ∞) := by
    funext ω
    by_cases h : τ ω ≤ n
    · simp [truncatedStoppingTime, min_eq_left h, min_eq_left (show (τ ω : ℕ∞) ≤ n by exact_mod_cast h)]
    · have h' := le_of_not_ge h
      simp [truncatedStoppingTime, min_eq_right h', min_eq_right (show (n : ℕ∞) ≤ τ ω by exact_mod_cast h')]
  rw [htime]
  exact stoppedValue_coe_eq_eval u _

omit [IsFiniteMeasure μ] in
/-- The expected product of the values at two ordered bounded stops equals the second moment
at the earlier stop. -/
private lemma boundedStoppedCrossTerm_eq_stoppedSquare
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    {σ ρ : Ω → ℕ∞} (hσ : IsStoppingTime ℱ σ) (hρ : IsStoppingTime ℱ ρ)
    (hσ_le_ρ : σ ≤ ρ) {N : ℕ} (hρ_le : ∀ ω, ρ ω ≤ N) :
    μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω] =
      μ[fun ω ↦ (stoppedValue X σ ω) ^ 2] := by
  have hX_memLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)).2 (hXsq k)
  have hσ_memLp : MemLp (stoppedValue X σ) 2 μ := by
    exact memLp_stoppedValue hσ hX_memLp (fun ω ↦ (hσ_le_ρ ω).trans (hρ_le ω))
  have hρ_memLp : MemLp (stoppedValue X ρ) 2 μ := by
    exact memLp_stoppedValue hρ hX_memLp hρ_le
  have hσ_meas :
      Measurable[hσ.measurableSpace] (stoppedValue X σ) :=
    measurable_stoppedValue hX.stronglyAdapted.isStronglyProgressive_of_discrete hσ
  have hρ_int : Integrable (stoppedValue X ρ) μ := by
    exact integrable_stoppedValue ℕ hρ hX.integrable hρ_le
  have hProd_int :
      Integrable (fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω) μ := by
    exact MemLp.integrable_mul hρ_memLp hσ_memLp
  have hCond :
      μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω | hσ.measurableSpace] =ᵐ[μ]
        fun ω ↦ (stoppedValue X σ ω) ^ 2 := by
    -- Condition at the earlier stop, pull out the measurable factor, and identify the remaining
    -- conditional expectation by optional sampling.
    calc
      μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω | hσ.measurableSpace] =ᵐ[μ]
          μ[stoppedValue X ρ | hσ.measurableSpace] * stoppedValue X σ := by
            exact condExp_mul_of_stronglyMeasurable_right hσ_meas.stronglyMeasurable
              hProd_int hρ_int
      _ =ᵐ[μ] stoppedValue X σ * stoppedValue X σ := by
            exact
              ((hX.stoppedValue_ae_eq_condExp_of_le hρ hσ hσ_le_ρ hρ_le).symm.mul
                Filter.EventuallyEq.rfl)
      _ =ᵐ[μ] fun ω ↦ (stoppedValue X σ ω) ^ 2 := by
            filter_upwards with ω
            simp [pow_two]
  -- Integrate the conditional-expectation identity to collapse the mixed term.
  calc
    μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω] =
        μ[μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω | hσ.measurableSpace]] := by
          symm
          exact integral_condExp hσ.measurableSpace_le
    _ = μ[fun ω ↦ (stoppedValue X σ ω) ^ 2] := by
          exact integral_congr_ae hCond

/-- For a square-integrable martingale and two ordered stops with a deterministic bound on the
later stop, the expected squared increment equals the difference of the expected square
variations. -/
theorem integral_stopped_sq_increment_eq_squareVariation_sub
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    {σ ρ : Ω → ℕ∞} (hσ : IsStoppingTime ℱ σ) (hρ : IsStoppingTime ℱ ρ)
    (hσ_le_ρ : σ ≤ ρ) {N : ℕ} (hρ_le : ∀ ω, ρ ω ≤ N) :
    μ[fun ω ↦ (stoppedValue X ρ ω - stoppedValue X σ ω) ^ 2] =
      μ[stoppedValue (⟨X⟩[ℱ, μ]) ρ] - μ[stoppedValue (⟨X⟩[ℱ, μ]) σ] := by
  have hσ_le : ∀ ω, σ ω ≤ N := fun ω ↦ (hσ_le_ρ ω).trans (hρ_le ω)
  have hX_memLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)).2 (hXsq k)
  have hσ_memLp : MemLp (stoppedValue X σ) 2 μ := by
    exact memLp_stoppedValue hσ hX_memLp hσ_le
  have hρ_memLp : MemLp (stoppedValue X ρ) 2 μ := by
    exact memLp_stoppedValue hρ hX_memLp hρ_le
  have hσ_sq_int : Integrable (fun ω ↦ (stoppedValue X σ ω) ^ 2) μ := by
    simpa [pow_two] using hσ_memLp.integrable_sq
  have hρ_sq_int : Integrable (fun ω ↦ (stoppedValue X ρ ω) ^ 2) μ := by
    simpa [pow_two] using hρ_memLp.integrable_sq
  have hCross_int :
      Integrable (fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω) μ := by
    exact MemLp.integrable_mul hρ_memLp hσ_memLp
  have hSecondMoment :
      μ[fun ω ↦ (stoppedValue X ρ ω - stoppedValue X σ ω) ^ 2] =
        μ[fun ω ↦ (stoppedValue X ρ ω) ^ 2] -
          (2 : ℝ) * μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω] +
          μ[fun ω ↦ (stoppedValue X σ ω) ^ 2] := by
    have hMid_int :
        Integrable
          (fun ω ↦
            (stoppedValue X ρ ω) ^ 2 -
              (2 : ℝ) * (stoppedValue X ρ ω * stoppedValue X σ ω)) μ := by
      exact hρ_sq_int.sub (hCross_int.const_mul (2 : ℝ))
    have hMid :
        μ[fun ω ↦
          (stoppedValue X ρ ω) ^ 2 -
            (2 : ℝ) * (stoppedValue X ρ ω * stoppedValue X σ ω)] =
          μ[fun ω ↦ (stoppedValue X ρ ω) ^ 2] -
            (2 : ℝ) * μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω] := by
      calc
        μ[fun ω ↦
          (stoppedValue X ρ ω) ^ 2 -
            (2 : ℝ) * (stoppedValue X ρ ω * stoppedValue X σ ω)] =
            μ[fun ω ↦ (stoppedValue X ρ ω) ^ 2] -
              μ[fun ω ↦ (2 : ℝ) * (stoppedValue X ρ ω * stoppedValue X σ ω)] := by
                simpa using integral_sub' hρ_sq_int (hCross_int.const_mul 2)
        _ = μ[fun ω ↦ (stoppedValue X ρ ω) ^ 2] -
              (2 : ℝ) * μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω] := by
                rw [integral_const_mul]
    have hDecomp :
        (fun ω ↦ (stoppedValue X ρ ω - stoppedValue X σ ω) ^ 2) =
          fun ω ↦
            ((stoppedValue X ρ ω) ^ 2 -
                (2 : ℝ) * (stoppedValue X ρ ω * stoppedValue X σ ω)) +
              (stoppedValue X σ ω) ^ 2 := by
      funext ω
      ring
    -- Expand the square and integrate term by term.
    calc
      μ[fun ω ↦ (stoppedValue X ρ ω - stoppedValue X σ ω) ^ 2] =
          μ[fun ω ↦
            ((stoppedValue X ρ ω) ^ 2 -
                (2 : ℝ) * (stoppedValue X ρ ω * stoppedValue X σ ω)) +
              (stoppedValue X σ ω) ^ 2] := by
            rw [hDecomp]
      _ = μ[fun ω ↦ (stoppedValue X ρ ω) ^ 2] -
            (2 : ℝ) * μ[fun ω ↦ stoppedValue X ρ ω * stoppedValue X σ ω] +
            μ[fun ω ↦ (stoppedValue X σ ω) ^ 2] := by
            rw [integral_add hMid_int hσ_sq_int, hMid]
  have hSquareVariation_int := integrable_squareVariation hX hXsq
  have hσ_variation_int := integrable_stoppedValue ℕ hσ hSquareVariation_int hσ_le
  have hρ_variation_int := integrable_stoppedValue ℕ hρ hSquareVariation_int hρ_le
  let M : ℕ → Ω → ℝ := fun k ω ↦ (X k ω) ^ 2 - (⟨X⟩[ℱ, μ]) k ω
  have hM : Martingale M ℱ μ := square_sub_squareVariation_martingale hX hXsq
  have hCompensated :
      μ[fun ω ↦ (stoppedValue X ρ ω) ^ 2] - μ[stoppedValue (⟨X⟩[ℱ, μ]) ρ] =
        μ[fun ω ↦ (stoppedValue X σ ω) ^ 2] - μ[stoppedValue (⟨X⟩[ℱ, μ]) σ] := by
    rw [← integral_sub' hρ_sq_int hρ_variation_int, ← integral_sub' hσ_sq_int hσ_variation_int]
    simpa only [M, stoppedValue, Pi.sub_apply] using
      martingale_expected_stoppedValue_eq_of_le_of_bounded hM hσ hρ hσ_le_ρ hρ_le
  have hCross := boundedStoppedCrossTerm_eq_stoppedSquare hX hXsq hσ hρ hσ_le_ρ hρ_le
  linarith [hSecondMoment, hCompensated, hCross]

/-- The bounded stopped martingale increments have second moment
exactly equal to the corresponding square-variation increment. -/
private lemma boundedStoppedSqIncrement_eq_squareVariationDiff
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) {n m : ℕ} (hnm : n ≤ m) :
    μ[fun ω ↦ (stoppedValue X (truncatedStoppingTime τ m) ω -
        stoppedValue X (truncatedStoppingTime τ n) ω) ^ 2] =
      μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ m)] -
        μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)] := by
  exact integral_stopped_sq_increment_eq_squareVariation_sub hX hXsq
    (hτ.min_const n) (hτ.min_const m)
    (fun ω ↦ min_le_min_left _ (show (n : ℕ∞) ≤ m by exact_mod_cast hnm))
    (fun ω ↦ min_le_right (τ ω : ℕ∞) m)

omit [IsFiniteMeasure μ] [SigmaFiniteFiltration μ ℱ] in
/-- Every bounded truncation of the stopped canonical square
variation is almost surely dominated by the full stopped square variation at `τ`. -/
private lemma stoppedSquareVariation_truncation_ae_le
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (n : ℕ) :
    stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n) ≤ᵐ[μ]
      stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞)) := by
  filter_upwards [squareVariation_ae_monotone hX hXsq] with ω hω
  calc
    stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n) ω =
        (⟨X⟩[ℱ, μ]) (min (τ ω) n) ω :=
      congrFun (stoppedValue_truncated_eq_eval (⟨X⟩[ℱ, μ]) n) ω
    _ ≤ (⟨X⟩[ℱ, μ]) (τ ω) ω := hω (min_le_left _ _)
    _ = stoppedValue (⟨X⟩[ℱ, μ]) (fun x ↦ (τ x : ℕ∞)) ω :=
      (congrFun (stoppedValue_coe_eq_eval (⟨X⟩[ℱ, μ]) τ) ω).symm

/-- Along each path, the truncated stopping times `τ ∧ n` stabilize
to `τ` once `n` reaches the stopping index. -/
private lemma truncatedStoppingTime_eventuallyEq (ω : Ω) :
    ∀ᶠ n in atTop, truncatedStoppingTime τ n ω = (fun ω ↦ (τ ω : ℕ∞)) ω := by
  -- After time `τ ω`, the minimum `min τ ω n` is exactly `τ ω`.
  refine Filter.eventually_atTop.2 ?_
  refine ⟨τ ω, fun n hn ↦ ?_⟩
  simp [truncatedStoppingTime, show ((τ ω : ℕ∞) ≤ n) by exact_mod_cast hn]

omit [IsFiniteMeasure μ] in
/-- Stopping a process at the truncations `τ ∧ n` is eventually
constant along every path, hence converges almost surely to the stop at `τ`. -/
private lemma stoppedValue_truncation_ae_tendsto {β : Type*} [TopologicalSpace β] (u : ℕ → Ω → β) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ stoppedValue u (truncatedStoppingTime τ n) ω) atTop
        (𝓝 (stoppedValue u (fun ω ↦ (τ ω : ℕ∞)) ω)) := by
  -- Each path is eventually constant because the truncation indices stabilize to `τ ω`.
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  have hEq : ∀ᶠ n in atTop, truncatedStoppingTime τ n ω = (fun ω ↦ (τ ω : ℕ∞)) ω :=
    truncatedStoppingTime_eventuallyEq ω
  have hStoppedEq :
      (fun n ↦ stoppedValue u (truncatedStoppingTime τ n) ω) =ᶠ[atTop]
        fun _ ↦ stoppedValue u (fun ω ↦ (τ ω : ℕ∞)) ω := by
    filter_upwards [hEq] with n hn
    simp [stoppedValue, hn]
  exact Filter.Tendsto.congr' hStoppedEq.symm tendsto_const_nhds

omit [IsFiniteMeasure μ] [SigmaFiniteFiltration μ ℱ] in
/-- The expectations of the stopped canonical square variation along
the bounded truncations converge to the expectation at `τ`. -/
private lemma truncatedSquareVariation_expectation_tendsto
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hAτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    Tendsto (fun n ↦ μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)]) atTop
      (𝓝 μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))]) := by
  have hSquareVariation_int := integrable_squareVariation hX hXsq
  have hTrunc_nonneg :
      ∀ n, ∀ᵐ ω ∂μ, 0 ≤ stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n) ω := by
    intro n
    filter_upwards [squareVariation_nonneg_ae hX hXsq] with ω hω
    have hEval :
        stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n) ω =
          (⟨X⟩[ℱ, μ]) (min (τ ω) n) ω :=
      congrFun (stoppedValue_truncated_eq_eval (⟨X⟩[ℱ, μ]) n) ω
    -- Reduce the bounded stop to deterministic evaluation before using pointwise nonnegativity.
    simpa [hEval] using hω (min (τ ω) n)
  have hBound :
      ∀ n, ∀ᵐ ω ∂μ,
        ‖stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n) ω‖ ≤
          stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞)) ω := by
    intro n
    filter_upwards
      [hTrunc_nonneg n, stoppedSquareVariation_truncation_ae_le hX hXsq n] with ω
        h_nonneg h_le
    -- The truncation is nonnegative and dominated by the full stopped square variation.
    simpa [Real.norm_eq_abs, abs_of_nonneg h_nonneg] using h_le
  have hMeas :
      ∀ n, AEStronglyMeasurable (stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)) μ := by
    intro n
    have hτn : IsStoppingTime ℱ (truncatedStoppingTime τ n) := hτ.min_const n
    exact
      (integrable_stoppedValue ℕ hτn hSquareVariation_int
        (fun ω ↦ min_le_right (τ ω : ℕ∞) n)).aestronglyMeasurable
  -- Route correction: use dominated convergence directly on the stopped square variation instead
  -- of trying to package this scalar limit through the later `L²` transport layer.
  simpa using
    tendsto_integral_of_dominated_convergence
      (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) hMeas hAτ hBound
      (stoppedValue_truncation_ae_tendsto (⟨X⟩[ℱ, μ]))

/-- The centered bounded truncation `X_{τ ∧ n} - X_0` has second
moment exactly equal to the expectation of the truncated square variation. -/
private lemma truncatedStoppedCenteredSquare_expectation_eq
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (n : ℕ) :
    μ[fun ω ↦ (stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) ^ 2] =
      μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)] := by
  have hStoppedZero : stoppedValue X (truncatedStoppingTime τ 0) = X 0 := by
    -- The truncation at level `0` evaluates the process at deterministic time `0`.
    simpa using (stoppedValue_truncated_eq_eval X 0)
  have hVariationZero : stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ 0) = 0 := by
    -- The canonical square variation starts at `0`, so the zero truncation vanishes.
    funext ω
    have hEval :
        stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ 0) ω =
          (⟨X⟩[ℱ, μ]) (min (τ ω) 0) ω :=
      congrFun (stoppedValue_truncated_eq_eval (⟨X⟩[ℱ, μ]) 0) ω
    simpa [squareVariation_zero] using hEval
  -- Normalize the `m = 0` bounded increment identity and collapse the zero-time terms.
  simpa [hStoppedZero, hVariationZero] using
    (boundedStoppedSqIncrement_eq_squareVariationDiff hX hXsq hτ (Nat.zero_le n))

omit [IsFiniteMeasure μ] [SigmaFiniteFiltration μ ℱ] in
/-- Each centered bounded truncation belongs to `L²(μ)`. -/
private lemma truncatedStoppedCentered_memLpTwo
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (n : ℕ) :
    MemLp (fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) 2 μ := by
  have hX_memLp : ∀ k, MemLp (X k) 2 μ := fun k ↦
    (memLp_two_iff_integrable_sq
      (((hX.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)).2 (hXsq k)
  let σn : Ω → ℕ∞ := truncatedStoppingTime τ n
  have hσn : IsStoppingTime ℱ σn := hτ.min_const n
  have hσn_le : ∀ ω, σn ω ≤ n := fun ω ↦ by
    simp [σn, truncatedStoppingTime]
  have hStopped : MemLp (stoppedValue X σn) 2 μ := by
    exact memLp_stoppedValue hσn hX_memLp hσn_le
  exact hStopped.sub (hX_memLp 0)

omit [SigmaFiniteFiltration μ ℱ] in
/-- The centered bounded truncations converge in measure to the
centered stopped value at the finite stopping time `τ`. -/
private lemma centeredStoppedTruncation_tendstoInMeasure
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) :
    TendstoInMeasure μ
      (fun n ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω)
      atTop
      (fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) := by
  have hMeas :
      ∀ n, AEStronglyMeasurable
        (fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) μ := by
    intro n
    exact (truncatedStoppedCentered_memLpTwo hX hXsq hτ n).aestronglyMeasurable
  have hAe :
      ∀ᵐ ω ∂μ,
        Tendsto
          (fun n ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω)
          atTop
          (𝓝 (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω)) := by
    filter_upwards [stoppedValue_truncation_ae_tendsto X] with ω hω
    -- Subtract the fixed initial value after the stopped process has already stabilized.
    simpa using hω.sub tendsto_const_nhds
  -- The pathwise stabilization of the truncations upgrades directly to convergence in measure.
  exact tendstoInMeasure_of_tendsto_ae hMeas hAe

omit [IsFiniteMeasure μ] [SigmaFiniteFiltration μ ℱ] in
/-- The truncated stopped square-variation expectations are bounded
above by the expectation at the full stopping time `τ`. -/
private lemma truncatedSquareVariation_expectation_le
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hAτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) (n : ℕ) :
    μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)] ≤
      μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))] := by
  have hSquareVariation_int := integrable_squareVariation hX hXsq
  have hτn : IsStoppingTime ℱ (truncatedStoppingTime τ n) := hτ.min_const n
  have hτn_int : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)) μ := by
    exact integrable_stoppedValue ℕ hτn hSquareVariation_int
      (fun ω ↦ min_le_right (τ ω : ℕ∞) n)
  -- The almost-sure monotonicity from the truncation order upgrades to the integral inequality.
  exact integral_mono_ae hτn_int hAτ
    (stoppedSquareVariation_truncation_ae_le hX hXsq n)

/-- The pairwise second moments of the centered bounded truncations
decay to `0`, because the corresponding square-variation expectations form a Cauchy sequence. -/
private lemma truncatedStoppedCenteredPairwiseSquare_expectation_tendsto_zero
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hAτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    Tendsto
      (fun nm : ℕ × ℕ ↦
        μ[fun ω ↦
          ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
            (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2])
      atTop (𝓝 0) := by
  let A : ℕ → ℝ := fun n ↦ μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)]
  have hA :
      Tendsto A atTop (𝓝 μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))]) :=
    truncatedSquareVariation_expectation_tendsto hX hXsq hτ hAτ
  have hAbs :
      Tendsto (fun nm : ℕ × ℕ ↦ |A nm.1 - A nm.2|) atTop (𝓝 0) := by
    have hA_fst :
        Tendsto (fun nm : ℕ × ℕ ↦ A nm.1) atTop (𝓝 μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))]) := by
      rw [← Filter.prod_atTop_atTop_eq]
      exact hA.comp tendsto_fst
    have hA_snd :
        Tendsto (fun nm : ℕ × ℕ ↦ A nm.2) atTop (𝓝 μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))]) := by
      rw [← Filter.prod_atTop_atTop_eq]
      exact hA.comp tendsto_snd
    have hProd :
        Tendsto (fun nm : ℕ × ℕ ↦ (A nm.1, A nm.2)) atTop
          (𝓝 (μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))], μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))])) := by
      simpa [nhds_prod_eq] using hA_fst.prodMk hA_snd
    -- The scalar square-variation expectations share the same limit, so their pairwise
    -- absolute differences tend to `0`.
    simpa [Function.comp_def] using
      ((((continuous_fst.sub continuous_snd).abs).continuousAt).tendsto.comp hProd)
  have hEq :
      (fun nm : ℕ × ℕ ↦
        μ[fun ω ↦
          ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
            (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2]) =
        fun nm : ℕ × ℕ ↦ |A nm.1 - A nm.2| := by
    funext nm
    rcases le_total nm.1 nm.2 with hnm | hmn
    · have hMoment :
          μ[fun ω ↦
            ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
              (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2] =
            A nm.2 - A nm.1 := by
        calc
          μ[fun ω ↦
            ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
              (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2] =
              μ[fun ω ↦
                (stoppedValue X (truncatedStoppingTime τ nm.2) ω -
                  stoppedValue X (truncatedStoppingTime τ nm.1) ω) ^ 2] := by
                congr 1
                funext ω
                ring
          _ = A nm.2 - A nm.1 := by
                simpa [A] using
                  (boundedStoppedSqIncrement_eq_squareVariationDiff hX hXsq hτ hnm)
      have hNonneg : 0 ≤ A nm.2 - A nm.1 := by
        rw [← hMoment]
        exact integral_nonneg fun ω ↦ sq_nonneg _
      have hNonpos : A nm.1 - A nm.2 ≤ 0 := by linarith
      simpa [abs_of_nonpos hNonpos] using hMoment
    · have hMoment :
          μ[fun ω ↦
            ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
              (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2] =
            A nm.1 - A nm.2 := by
        calc
          μ[fun ω ↦
            ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
              (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2] =
              μ[fun ω ↦
                (stoppedValue X (truncatedStoppingTime τ nm.1) ω -
                  stoppedValue X (truncatedStoppingTime τ nm.2) ω) ^ 2] := by
                congr 1
                funext ω
                ring
          _ = A nm.1 - A nm.2 := by
                simpa [A] using
                  (boundedStoppedSqIncrement_eq_squareVariationDiff hX hXsq hτ hmn)
      have hNonneg : 0 ≤ A nm.1 - A nm.2 := by
        rw [← hMoment]
        exact integral_nonneg fun ω ↦ sq_nonneg _
      simpa [abs_of_nonneg hNonneg] using hMoment
  -- The bounded stopped-increment identity turns the pairwise centered second moments into the
  -- pairwise absolute differences of the truncated square-variation expectations.
  rw [hEq]
  exact hAbs

/-- The pairwise `L²` seminorms of the centered bounded truncations
decay to `0`, which is the exact bridge needed for the `Lp` Cauchy criterion. -/
private lemma truncatedStoppedCenteredPairwiseELpNorm_tendsto_zero
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hAτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    Tendsto
      (fun nm : ℕ × ℕ ↦
        eLpNorm
          (fun ω ↦
            (stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
            (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω))
          2 μ)
      atTop (𝓝 0) := by
  have hSq :
      Tendsto
        (fun nm : ℕ × ℕ ↦
          μ[fun ω ↦
            ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
              (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2])
        atTop (𝓝 0) :=
    truncatedStoppedCenteredPairwiseSquare_expectation_tendsto_zero hX hXsq hτ hAτ
  have hSqrt :
      Tendsto
        (fun nm : ℕ × ℕ ↦
          Real.sqrt
            (μ[fun ω ↦
              ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
                (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2]))
        atTop (𝓝 0) := by
    -- Take square roots after the scalar second moments have already been shown to vanish.
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hSq
  have hEq :
      (fun nm : ℕ × ℕ ↦
        eLpNorm
          (fun ω ↦
            (stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
              (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω))
          2 μ) =
        fun nm : ℕ × ℕ ↦
          ENNReal.ofReal
            (Real.sqrt
              (μ[fun ω ↦
                ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
                  (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2])) := by
    funext nm
    let f : Ω → ℝ := fun ω ↦
      (stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
        (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)
    have hf : MemLp f 2 μ := by
      exact
        (truncatedStoppedCentered_memLpTwo hX hXsq hτ nm.1).sub
          (truncatedStoppedCentered_memLpTwo hX hXsq hτ nm.2)
    calc
      eLpNorm f 2 μ = ENNReal.ofReal (ENNReal.toReal (eLpNorm f 2 μ)) := by
        exact (ENNReal.ofReal_toReal hf.eLpNorm_ne_top).symm
      _ = ENNReal.ofReal (lpNorm f 2 μ) := by
        rw [toReal_eLpNorm]
      _ = ENNReal.ofReal (Real.sqrt (μ[fun ω ↦ f ω ^ 2])) := by
        rw [lpNorm_two_eq_sqrt_integral_sq hf]
      _ = ENNReal.ofReal
            (Real.sqrt
              (μ[fun ω ↦
                ((stoppedValue X (truncatedStoppingTime τ nm.1) ω - X 0 ω) -
                  (stoppedValue X (truncatedStoppingTime τ nm.2) ω - X 0 ω)) ^ 2])) := by
        rfl
  -- Rewrite the `L²` seminorms through the canonical square-root formula and inherit the scalar
  -- second-moment limit.
  rw [hEq]
  simpa using ENNReal.tendsto_ofReal hSqrt

/-- For a square-integrable martingale whose square variation is integrable at a finite stop,
the centered bounded truncations converge in `L²(μ)` to the centered stopped value. -/
theorem tendstoInLp_two_stoppedValue_min_sub_initial
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hAτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    TendstoInLp 2 μ
      (fun n ω ↦ stoppedValue X (fun x ↦ min (τ x : ℕ∞) n) ω - X 0 ω)
      (fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) := by
  let fSeq : ℕ → Ω → ℝ := fun n ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω
  change TendstoInLp 2 μ fSeq (fun ω ↦ stoppedValue X (fun x ↦ (τ x : ℕ∞)) ω - X 0 ω)
  have hMemLp : ∀ n, MemLp (fSeq n) 2 μ := by
    intro n
    simpa [fSeq] using truncatedStoppedCentered_memLpTwo hX hXsq hτ n
  let fLp : ℕ → Lp ℝ 2 μ := fun n ↦ (hMemLp n).toLp (fSeq n)
  have hPairwiseEq :
      (fun nm : ℕ × ℕ ↦ eLpNorm (⇑(fLp nm.1) - ⇑(fLp nm.2)) 2 μ) =
        fun nm : ℕ × ℕ ↦ eLpNorm (fSeq nm.1 - fSeq nm.2) 2 μ := by
    funext nm
    apply eLpNorm_congr_ae
    filter_upwards [hMemLp nm.1 |>.coeFn_toLp, hMemLp nm.2 |>.coeFn_toLp] with ω h₁ h₂
    simp [fLp, h₁, h₂]
  have hCauchy : CauchySeq fLp := by
    -- Route correction: first obtain the abstract `L²` limit in the canonical `Lp` space, then
    -- identify it with the concrete stopped value in measure.
    exact (Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm fLp).2 <| by
      rw [hPairwiseEq]
      exact
        truncatedStoppedCenteredPairwiseELpNorm_tendsto_zero hX hXsq hτ hAτ
  obtain ⟨f, hfLp⟩ :=
    (MeasureTheory.exists_tendstoInLp_iff_cauchySeq fSeq hMemLp).2 hCauchy
  have hMeasure :
      TendstoInMeasure μ fSeq atTop (fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) :=
    centeredStoppedTruncation_tendstoInMeasure hX hXsq hτ
  have hLimitAe :
      f =ᵐ[μ] (fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) :=
    MeasureTheory.TendstoInLp.ae_eq_of_tendstoInMeasure hfLp hMeasure
  have hTargetMemLp :
      MemLp (fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) 2 μ := by
    exact (memLp_congr_ae hLimitAe).1 hfLp.memLp
  refine (tendstoInLp_iff_tendsto_eLpNorm).2 ?_
  refine ⟨hMemLp, hTargetMemLp, ?_⟩
  have hNormEq :
      (fun n ↦ eLpNorm (fSeq n - fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) 2 μ) =
        fun n ↦ eLpNorm (fSeq n - f) 2 μ := by
    funext n
    apply eLpNorm_congr_ae
    filter_upwards [hLimitAe] with ω hω
    simp [hω]
  -- Replace the abstract `Lp` limit by the concrete stopped value using a.e.-uniqueness.
  simpa only [hNormEq, fSeq] using hfLp.tendsto_eLpNorm

/-- On a finite measure space, the centered bounded truncations also
converge to the centered stopped value in `L¹(μ)`. -/
private lemma truncatedStoppedCentered_tendstoInL1
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hAτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    Tendsto
      (fun n ↦
        eLpNorm
          (fun ω ↦
            (stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) -
              (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω))
          1 μ)
      atTop (𝓝 0) := by
  let fSeq : ℕ → Ω → ℝ := fun n ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω
  let f : Ω → ℝ := fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω
  have hLpTwo : TendstoInLp 2 μ fSeq f :=
    tendstoInLp_two_stoppedValue_min_sub_initial hX hXsq hτ hAτ
  have hL2 :
      Tendsto (fun n ↦ eLpNorm (fSeq n - f) 2 μ) atTop (𝓝 0) :=
    hLpTwo.tendsto_eLpNorm
  have hBound :
      ∀ n,
        eLpNorm (fSeq n - f) 1 μ ≤
          eLpNorm (fSeq n - f) 2 μ *
            μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) := by
    intro n
    -- Compare the `L¹` and `L²` seminorms on the finite measure space.
    simpa using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
        ((hLpTwo.memLpSeq n).sub hLpTwo.memLp).aestronglyMeasurable :
          eLpNorm (fSeq n - f) 1 μ ≤
            eLpNorm (fSeq n - f) 2 μ *
              μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
  have hFactorNeTop :
      μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ := by
    have hExponentNonneg :
        0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal := by
      norm_num
    exact ENNReal.rpow_ne_top_of_nonneg hExponentNonneg (by finiteness)
  have hUpper :
      Tendsto
        (fun n ↦
          eLpNorm (fSeq n - f) 2 μ *
            μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal))
        atTop (𝓝 0) := by
    simpa [mul_comm, zero_mul] using
      ENNReal.Tendsto.const_mul hL2 (Or.inr hFactorNeTop)
  -- Squeeze the `L¹` seminorms between `0` and the vanishing `L²` upper bound.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper ?_ ?_
  · intro n
    exact bot_le
  · intro n
    exact hBound n

/-- The second moments of the centered bounded truncations converge
to the second moment at the true finite stopping time. -/
private lemma truncatedStoppedCenteredSquare_expectation_tendsto
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (hAτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    Tendsto
      (fun n ↦ μ[fun ω ↦ (stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) ^ 2])
      atTop
      (𝓝 μ[fun ω ↦ (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) ^ 2]) := by
  let fSeq : ℕ → Ω → ℝ := fun n ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω
  let f : Ω → ℝ := fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω
  have hLp :
      TendstoInLp 2 μ fSeq f :=
    tendstoInLp_two_stoppedValue_min_sub_initial hX hXsq hτ hAτ
  have hMemLp : ∀ n, MemLp (fSeq n) 2 μ := by
    intro n
    simpa [fSeq] using truncatedStoppedCentered_memLpTwo hX hXsq hτ n
  have hf : MemLp f 2 μ := hLp.memLp
  have hNormSq :
      Tendsto (fun n ↦ ‖(hMemLp n).toLp (fSeq n)‖ ^ 2) atTop (𝓝 (‖hf.toLp f‖ ^ 2)) := by
    -- Pass to the canonical `Lp` limit first, then apply continuity of the squared norm.
    exact ((continuous_norm.pow 2).tendsto _).comp hLp.tendsto_toLp
  have hNormSq_eq :
      (fun n ↦ ‖(hMemLp n).toLp (fSeq n)‖ ^ 2) =
        fun n ↦ μ[fun ω ↦ (fSeq n ω) ^ 2] := by
    funext n
    exact MeasureTheory.L2.toLp_norm_sq_eq_integral_sq (hMemLp n)
  have hLimit_eq : ‖hf.toLp f‖ ^ 2 = μ[fun ω ↦ (f ω) ^ 2] :=
    MeasureTheory.L2.toLp_norm_sq_eq_integral_sq hf
  -- The owner-level `Lp` convergence now matches the scalar second-moment statement exactly.
  rw [hNormSq_eq, hLimit_eq] at hNormSq
  simpa [fSeq, f] using hNormSq

omit [IsFiniteMeasure μ] in
/-- Every centered bounded truncation has expectation `0`. -/
private lemma truncatedStoppedCentered_integral_eq_zero
    (hX : Martingale X ℱ μ) (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞))) (n : ℕ) :
    μ[fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω] = 0 := by
  have hStopped_int :
      Integrable (stoppedValue X (truncatedStoppingTime τ n)) μ := by
    exact integrable_stoppedValue ℕ (hτ.min_const n) hX.integrable
      (fun ω ↦ min_le_right (τ ω : ℕ∞) n)
  have hIntegral_sub :
      ∫ ω, (stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) ∂μ =
        ∫ ω, stoppedValue X (truncatedStoppingTime τ n) ω ∂μ - ∫ ω, X 0 ω ∂μ := by
    simpa using integral_sub' hStopped_int (hX.integrable 0)
  -- Subtract the initial expectation from the bounded optional-sampling identity.
  calc
    μ[fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω] =
        ∫ ω, stoppedValue X (truncatedStoppingTime τ n) ω ∂μ - ∫ ω, X 0 ω ∂μ := hIntegral_sub
    _ = 0 := by
          have hτn : IsStoppingTime ℱ (truncatedStoppingTime τ n) := hτ.min_const n
          have hτn_le : ∀ ω, truncatedStoppingTime τ n ω ≤ n :=
            fun ω ↦ min_le_right (τ ω : ℕ∞) n
          have hZero_le : (fun _ : Ω ↦ ((0 : ℕ) : ℕ∞)) ≤ truncatedStoppingTime τ n :=
            fun ω ↦ by exact_mod_cast (zero_le : (0 : ℕ∞) ≤ truncatedStoppingTime τ n ω)
          have hMean := martingale_expected_stoppedValue_eq_of_le_of_bounded hX
            (isStoppingTime_const ℱ (0 : ℕ)) hτn hZero_le hτn_le
          rw [stoppedValue_const] at hMean
          rw [hMean, sub_self]

/-- If the square variation of a square-integrable martingale at a finite stopping time is
integrable, its expectation equals the expected squared increment from time zero. -/
theorem integral_stopped_sq_sub_eq_squareVariation_of_integrable
    (τ : Ω → ℕ) [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞)))
    (hSquareVariationτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    μ[fun ω ↦ (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) ^ 2] =
      μ[stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))] := by
  have hMoment := truncatedStoppedCenteredSquare_expectation_tendsto hX hXsq hτ hSquareVariationτ
  have hVariation := truncatedSquareVariation_expectation_tendsto hX hXsq hτ hSquareVariationτ
  have hMomentEq :
      (fun n ↦ μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)]) =
        fun n ↦ μ[fun ω ↦ (stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) ^ 2] := by
    funext n
    exact (truncatedStoppedCenteredSquare_expectation_eq hX hXsq hτ n).symm
  have hMoment' :
      Tendsto
        (fun n ↦ μ[stoppedValue (⟨X⟩[ℱ, μ]) (truncatedStoppingTime τ n)])
        atTop
        (𝓝 μ[fun ω ↦ (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) ^ 2]) := by
    -- Replace the scalar second moments of the truncations by the matching square-variation
    -- expectations before comparing the two limits.
    rw [hMomentEq]
    exact hMoment
  -- The two limit descriptions of the same truncation sequence force the claimed identity.
  simpa using tendsto_nhds_unique hMoment' hVariation

/-- A square-integrable martingale stopped at a finite time with integrable stopped square
variation has the same mean as at time zero. -/
theorem integral_stoppedValue_eq_initial_of_squareVariation
    (τ : Ω → ℕ) [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ) (hXsq : ∀ n, Integrable (fun ω ↦ (X n ω) ^ 2) μ)
    (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞)))
    (hSquareVariationτ : Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τ ω : ℕ∞))) μ) :
    μ[stoppedValue X (fun ω ↦ (τ ω : ℕ∞))] = μ[X 0] := by
  have hLpTwo := tendstoInLp_two_stoppedValue_min_sub_initial hX hXsq hτ hSquareVariationτ
  have hf_integrable :
      Integrable (fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) μ := by
    -- Lower the limit from `L²` to `L¹` to access continuity of the integral.
    exact memLp_one_iff_integrable.1 <| hLpTwo.memLp.mono_exponent (by norm_num)
  have hSeq_integrable :
      ∀ n, Integrable (fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω) μ := by
    intro n
    exact memLp_one_iff_integrable.1 <|
      (truncatedStoppedCentered_memLpTwo hX hXsq hτ n).mono_exponent (by norm_num)
  have hCentered :
      Tendsto
        (fun n ↦ μ[fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω])
        atTop
        (𝓝 μ[fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω]) := by
    -- Apply continuity of the Bochner integral after the centered truncations converge in `L¹`.
    exact MeasureTheory.tendsto_integral_of_L1'
      (fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω)
      (Filter.Eventually.of_forall hSeq_integrable)
      (truncatedStoppedCentered_tendstoInL1 hX hXsq hτ hSquareVariationτ)
  have hCenteredZeroSeq :
      Tendsto
        (fun n ↦ μ[fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω])
        atTop
        (𝓝 (0 : ℝ)) := by
    -- Every bounded truncation already has mean zero by bounded optional sampling.
    have hZeroEq :
        (fun n ↦ μ[fun ω ↦ stoppedValue X (truncatedStoppingTime τ n) ω - X 0 ω]) =
          fun _ : ℕ ↦ (0 : ℝ) := by
      funext n
      exact truncatedStoppedCentered_integral_eq_zero hX hτ n
    rw [hZeroEq]
    exact tendsto_const_nhds
  have hCenteredZero :
      μ[fun ω ↦ stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω] = 0 :=
    tendsto_nhds_unique hCentered hCenteredZeroSeq
  have hStopped_int :
      Integrable (stoppedValue X (fun ω ↦ (τ ω : ℕ∞))) μ := by
    have hSum :
        Integrable (fun ω ↦ (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) + X 0 ω) μ :=
      hf_integrable.add (hX.integrable 0)
    simpa [sub_add_cancel] using hSum
  have hDifference :
      μ[stoppedValue X (fun ω ↦ (τ ω : ℕ∞))] - μ[X 0] = 0 := by
    calc
      μ[stoppedValue X (fun ω ↦ (τ ω : ℕ∞))] - μ[X 0] =
          ∫ ω, (stoppedValue X (fun ω ↦ (τ ω : ℕ∞)) ω - X 0 ω) ∂μ := by
        symm
        exact integral_sub' hStopped_int (hX.integrable 0)
      _ = 0 := by
        simpa using hCenteredZero
  exact sub_eq_zero.mp hDifference

end MeasureTheory.Martingale
