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

public import ReasLib.Probability.Martingale.ContinuousSampling
import ReasLib.MeasureTheory.Function.L2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Notation
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Optional stopping with continuous square variation

A continuous square-variation process starts at zero, has continuous
nondecreasing paths, and compensates the square of the original process
to give a continuous local martingale. Stopping a continuous local
martingale strictly before its terminal time preserves its initial
expectation when the stopped square variation is integrable. With a
square-integrable initial value the stopped process is a martingale
with uniformly bounded `L²` seminorms.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration NNReal mΩ}
variable {M A : NNReal → Ω → ℝ} {τ τ₀ : Ω → ENNReal}

/-- A continuous square-variation process for M is adapted, starts at zero, and has continuous,
increasing paths. The compensated square M² − A is a continuous local martingale. -/
structure IsContinuousSquareVariationProcess
    (ℱ : Filtration NNReal mΩ) (μ : Measure Ω)
    (M A : NNReal → Ω → ℝ) : Prop where
  zero : A 0 = 0
  adapted : Adapted ℱ A
  continuous : ∀ ω : Ω, Continuous (fun t : NNReal ↦ A t ω)
  monotone : ∀ ω : Ω, Monotone (fun t : NNReal ↦ A t ω)
  local_martingale_sq_sub :
    IsContinuousLocalMartingale ℱ μ (fun t ω ↦ M t ω ^ 2 - A t ω)

private lemma stoppedProcess_at_zero (X : NNReal → Ω → ℝ) (σ : Ω → ENNReal) :
    stoppedProcess X σ 0 = X 0 := by
  funext ω
  exact stoppedProcess_eq_of_le (show ((0 : NNReal) : WithTop NNReal) ≤ σ ω from bot_le)

private lemma stoppedProcess_sq_sub
    {σ : Ω → ENNReal} :
    stoppedProcess (fun t ω ↦ M t ω ^ 2 - A t ω) σ =
      fun t ω ↦ (stoppedProcess M σ t ω) ^ 2 - stoppedProcess A σ t ω := by
  funext t ω
  -- Proof comment: all three terms evaluate the underlying processes at the same clipped time
  -- `min t σ(ω)`, so this is a direct unfolding computation.
  simp [stoppedProcess]

/-- Stopping both a process and its continuous square variation transports the square-variation laws. -/
def stoppedSquareVariationProcess
    (hA : IsContinuousSquareVariationProcess ℱ μ M A)
    {σ : Ω → ENNReal} (hσ : IsStoppingTime ℱ σ) :
    IsContinuousSquareVariationProcess ℱ μ (stoppedProcess M σ) (stoppedProcess A σ) := by
  have hZero : stoppedProcess A σ 0 = 0 := by
    -- Proof comment: stopping at time `0` leaves the bracket at its initial value `A 0 = 0`.
    rw [stoppedProcess_at_zero, hA.zero]
  have hAdapted : Adapted ℱ (stoppedProcess A σ) :=
    -- Proof comment: adaptedness is preserved because stopping only composes with the clipped
    -- time.
    (hA.adapted.stronglyAdapted.stoppedProcess hA.continuous hσ).adapted
  have hContinuous : ∀ ω : Ω, Continuous fun t : NNReal ↦ stoppedProcess A σ t ω :=
    -- Proof comment: continuity of each bracket path is preserved by the time-clipping map.
    continuous_stoppedProcess_of_continuous hA.continuous
  have hMonotone : ∀ ω : Ω, Monotone (fun t : NNReal ↦ stoppedProcess A σ t ω) := by
    intro ω s t hst
    change A (min (s : WithTop NNReal) (σ ω)).untopA ω ≤
      A (min (t : WithTop NNReal) (σ ω)).untopA ω
    apply hA.monotone ω
    apply WithTop.untopA_mono (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hst)
  have hLocalMartingale :
      IsContinuousLocalMartingale ℱ μ
        (fun t ω ↦ (stoppedProcess M σ t ω) ^ 2 - stoppedProcess A σ t ω) := by
    -- Proof comment: stop the local martingale `M² - A` and then rewrite it into the canonical
    -- square-minus-stopped-bracket normal form.
    have hLocal :
        IsLocalMartingale ℱ μ
          (fun t ω ↦ (stoppedProcess M σ t ω) ^ 2 - stoppedProcess A σ t ω) := by
      simpa [stoppedProcess_sq_sub] using
        isLocalMartingale_stoppedProcess
          (ℱ := ℱ) (M := fun t ω ↦ M t ω ^ 2 - A t ω)
          hA.local_martingale_sq_sub.local_martingale hA.local_martingale_sq_sub.continuous hσ
    have hLocalCont :
        ∀ ω : Ω, Continuous fun t : NNReal ↦
          (stoppedProcess M σ t ω) ^ 2 - stoppedProcess A σ t ω := by
      simpa [stoppedProcess_sq_sub] using
        continuous_stoppedProcess_of_continuous
          (X := fun t ω ↦ M t ω ^ 2 - A t ω) hA.local_martingale_sq_sub.continuous
    exact ⟨hLocal, hLocalCont⟩
  exact ⟨hZero, hAdapted, hContinuous, hMonotone, hLocalMartingale⟩

/-- A continuous square-variation witness implies integrability of the initial square. -/
lemma integrable_initialSquare_of_continuousSquareVariationProcess
    (hA : IsContinuousSquareVariationProcess ℱ μ M A) :
    Integrable (fun ω ↦ (M 0 ω) ^ 2) μ := by
  rcases (isLocalMartingale_iff ℱ μ (fun t ω ↦ M t ω ^ 2 - A t ω)).1
      hA.local_martingale_sq_sub.local_martingale with ⟨_, τSeq, hτSeq⟩
  have hInt :
      Integrable (stoppedProcess (fun t ω ↦ M t ω ^ 2 - A t ω) (τSeq 0) 0) μ :=
    (((isLocalizingSequence_iff ℱ μ _ τSeq).1 hτSeq).2.2 0).1.integrable 0
  -- Proof comment: at time `0` the stopped square-minus-bracket process is exactly `M 0 ^ 2`
  -- because the bracket starts at `0`.
  simpa only [stoppedProcess_at_zero, hA.zero, Pi.zero_apply, sub_zero] using hInt

private lemma ae_eventually_le_localizingApprox_of_lt
    {τSeq : ℕ → Ω → ENNReal}
    (hApprox : IsStoppingTimeApproximationUpTo ℱ μ τSeq τ)
    (hτ₀_lt : ∀ ω, τ₀ ω < τ ω) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, τ₀ ω ≤ τSeq n ω := by
  rcases hApprox with ⟨_, _, hlim⟩
  filter_upwards [hlim] with ω hω
  rcases hω with ⟨_, hωtendsto⟩
  -- Proof comment: since `τSeq n ω → τ ω` and `τ₀ ω < τ ω`, the tail of the approximation stays
  -- above `τ₀ ω`.
  exact (hωtendsto.eventually (eventually_gt_nhds (hτ₀_lt ω))).mono fun _ hn ↦ hn.le

private lemma stoppedValue_sq_sub_of_finiteStop
    {X B : NNReal → Ω → ℝ} {σ : Ω → ENNReal} (_hσ_fin : ∀ ω, σ ω ≠ ∞) :
    stoppedValue (fun t ω ↦ X t ω ^ 2 - B t ω) σ =
      fun ω ↦ (stoppedValue X σ ω) ^ 2 - stoppedValue B σ ω := by
  funext ω
  -- Proof comment: at a finite stop, every term is evaluated at the same clipped deterministic
  -- time `σ(ω).untopA`.
  rfl

private lemma ae_eventually_le_stoppingApprox_top_of_finite
    {κ : ℕ → Ω → ENNReal}
    (hκ : IsStoppingTimeApproximationUpTo ℱ μ κ (fun _ ↦ (∞ : ENNReal)))
    {σ : Ω → ENNReal} (hσ_fin : ∀ ω, σ ω ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, σ ω ≤ κ n ω :=
  ae_eventually_le_localizingApprox_of_lt hκ (fun ω ↦ lt_top_iff_ne_top.mpr (hσ_fin ω))

/-- At a finite stopping time below a stop giving a deterministically bounded martingale,
the second moment equals the initial second moment plus the expected square variation,
provided the terminal square variation is integrable. -/
lemma stoppedValue_sq_integrable_and_integral_eq_of_bounded_stop
    (hA : IsContinuousSquareVariationProcess ℱ μ M A)
    {σ τ' : Ω → ENNReal}
    (hτ' : IsStoppingTime ℱ τ') (hσ : IsStoppingTime ℱ σ)
    (hσ_fin : ∀ ω : Ω, σ ω ≠ ∞) (hσ_le : ∀ ω, σ ω ≤ τ' ω)
    (hOwner : Martingale (stoppedProcess M τ') ℱ μ)
    (hOwner_bdd : IsBoundedProcess (stoppedProcess M τ'))
    (hAσ : Integrable (stoppedValue A σ) μ) :
    Integrable (fun ω ↦ (stoppedValue M σ ω) ^ 2) μ ∧
      μ[fun ω ↦ (stoppedValue M σ ω) ^ 2] =
        μ[fun ω ↦ (M 0 ω) ^ 2] + μ[stoppedValue A σ] := by
  let Y : NNReal → Ω → ℝ := fun t ω ↦
    (stoppedProcess M τ' t ω) ^ 2 - stoppedProcess A τ' t ω
  have hSquareStopped := stoppedSquareVariationProcess hA hτ'
  have hY : IsContinuousLocalMartingale ℱ μ Y := hSquareStopped.local_martingale_sq_sub
  obtain ⟨κ, hκ⟩ := hY.localizing_sequence
  obtain ⟨hκStop, _, hκMart⟩ := (isLocalizingSequence_iff ℱ μ Y κ).1 hκ
  let σκ : ℕ → Ω → ENNReal := fun k ω ↦ min (min (σ ω) (κ k ω)) (k : ENNReal)
  have hσκ_stop (k : ℕ) : IsStoppingTime ℱ (σκ k) := by
    exact (hσ.min (hκStop k)).min_const (k : NNReal)
  have hσκ_bdd (k : ℕ) : ∀ ω, σκ k ω ≤ ((k : NNReal) : ENNReal) := by
    intro ω
    simpa [σκ] using (min_le_right (min (σ ω) (κ k ω)) (k : ENNReal))
  have hσκ_fin (k : ℕ) (ω : Ω) : σκ k ω ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (hσκ_bdd k ω)
  have hσκ_le_κ (k : ℕ) (ω : Ω) : σκ k ω ≤ κ k ω :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hσκ_le_σ (k : ℕ) (ω : Ω) : σκ k ω ≤ σ ω :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hExpectedApprox (k : ℕ) : μ[stoppedValue Y (σκ k)] = μ[Y 0] := by
    have hSample := integral_stoppedValue_eq_initial_of_bounded_stop (hκMart k).1
      (continuous_stoppedProcess_of_continuous hY.continuous) (hσκ_stop k) ⟨(k : NNReal), hσκ_bdd k⟩
    rw [stoppedValue_stoppedProcess_eq_stoppedValue_of_le (hσκ_le_κ k) (hσκ_fin k)] at hSample
    simpa only [stoppedProcess_at_zero] using hSample
  obtain ⟨C, hC_nonneg, hC⟩ := hOwner_bdd
  let G : Ω → ℝ := fun ω ↦ C ^ 2 + stoppedValue A σ ω
  have hG_int : Integrable G μ := by
    simpa [G] using (integrable_const (C ^ 2)).add hAσ
  have hApprox_meas :
      ∀ k : ℕ, AEStronglyMeasurable (stoppedValue Y (σκ k)) μ := by
    intro k
    exact
      (measurable_stoppedValue
        (hY.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hY.continuous)
        (hσκ_stop k) |>.mono (hσκ_stop k).measurableSpace_le le_rfl).aestronglyMeasurable
  have hApprox_dom :
      ∀ k : ℕ, ∀ᵐ ω ∂μ, ‖stoppedValue Y (σκ k) ω‖ ≤ G ω := by
    intro k
    filter_upwards with ω
    have hStoppedBound :
        |stoppedValue (stoppedProcess M τ') (σκ k) ω| ≤ C := by
      -- Proof comment: the bounded owner controls the stopped value because it controls every
      -- deterministic-time slice of the owner process.
      simpa [stoppedValue, Real.norm_eq_abs] using hC ((σκ k ω).untopA) ω
    have hVariation_nonneg :
        0 ≤ stoppedValue (stoppedProcess A τ') (σκ k) ω := by
      exact
        stoppedValue_nonneg_of_monotone_zero
          (X := stoppedProcess A τ') hSquareStopped.zero hSquareStopped.monotone
          (σ := σκ k) ω
    have hVariation_le :
        stoppedValue (stoppedProcess A τ') (σκ k) ω ≤ stoppedValue A σ ω := by
      have hMono :
          stoppedValue (stoppedProcess A τ') (σκ k) ω ≤
            stoppedValue (stoppedProcess A τ') σ ω :=
        stoppedValue_le_stoppedValue_of_monotone
          (X := stoppedProcess A τ') hSquareStopped.monotone
          (σ := σκ k) (ρ := σ) (hσκ_le_σ k) hσ_fin ω
      have hRewriteA :
          stoppedValue (stoppedProcess A τ') σ = stoppedValue A σ :=
        stoppedValue_stoppedProcess_eq_stoppedValue_of_le
          (X := A) (σ := σ) (τ := τ') hσ_le hσ_fin
      simpa [hRewriteA] using hMono
    have hStoppedSqLe : (stoppedValue (stoppedProcess M τ') (σκ k) ω) ^ 2 ≤ C ^ 2 := by
      exact (sq_le_sq.mpr (by simpa [abs_of_nonneg hC_nonneg] using hStoppedBound))
    have hRewriteYω :
        stoppedValue Y (σκ k) ω =
          (stoppedValue (stoppedProcess M τ') (σκ k) ω) ^ 2 -
            stoppedValue (stoppedProcess A τ') (σκ k) ω := by
      simpa [Y] using
        congrFun
          (stoppedValue_sq_sub_of_finiteStop
            (X := stoppedProcess M τ') (B := stoppedProcess A τ') (σ := σκ k) (hσκ_fin k))
          ω
    rw [hRewriteYω]
    calc
      ‖(stoppedValue (stoppedProcess M τ') (σκ k) ω) ^ 2 -
            stoppedValue (stoppedProcess A τ') (σκ k) ω‖
          ≤ ‖(stoppedValue (stoppedProcess M τ') (σκ k) ω) ^ 2‖ +
              ‖stoppedValue (stoppedProcess A τ') (σκ k) ω‖ := by
                exact norm_sub_le _ _
      _ = (stoppedValue (stoppedProcess M τ') (σκ k) ω) ^ 2 +
            stoppedValue (stoppedProcess A τ') (σκ k) ω := by
              rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hVariation_nonneg]
      _ ≤ C ^ 2 + stoppedValue A σ ω := by
            linarith
  have hEventually :
      ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, σ ω ≤ κ k ω :=
    ae_eventually_le_stoppingApprox_top_of_finite
      (ℱ := ℱ) (μ := μ) hκ.stoppingTimeApproximationUpTo hσ_fin
  have hApprox_tendsto :
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ stoppedValue Y (σκ k) ω) atTop (𝓝 (stoppedValue Y σ ω)) := by
    filter_upwards [hEventually] with ω hω
    have hEventuallyEq :
        (fun k ↦ stoppedValue Y (σκ k) ω) =ᶠ[atTop] fun _ ↦ stoppedValue Y σ ω := by
      have hNat : ∀ᶠ k : ℕ in atTop, σ ω < (k : ENNReal) :=
        ENNReal.tendsto_nat_nhds_top (Ioi_mem_nhds (lt_top_iff_ne_top.mpr (hσ_fin ω)))
      filter_upwards [hω, hNat] with k hk hkn
      have hσk_eq : σκ k ω = σ ω := by
        simp [σκ, min_eq_left hk, min_eq_left hkn.le]
      simp [hσk_eq, stoppedValue]
    -- Proof comment: once the auxiliary localizer has moved past the finite stop `σ(ω)`, the
    -- extra localization disappears.
    exact Tendsto.congr' hEventuallyEq.symm tendsto_const_nhds
  have hApproxIntegral_tendsto :
      Tendsto (fun k : ℕ ↦ μ[stoppedValue Y (σκ k)]) atTop (𝓝 μ[stoppedValue Y σ]) :=
    tendsto_integral_of_dominated_convergence G hApprox_meas hG_int hApprox_dom hApprox_tendsto
  have hApproxConst_tendsto :
      Tendsto (fun k : ℕ ↦ μ[stoppedValue Y (σκ k)]) atTop (𝓝 μ[Y 0]) := by
    have hSeqEq : (fun k : ℕ ↦ μ[stoppedValue Y (σκ k)]) = fun _ : ℕ ↦ μ[Y 0] := by
      funext k
      exact hExpectedApprox k
    simpa [hSeqEq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ μ[Y 0]) atTop (𝓝 μ[Y 0]))
  have hCompensatedEq :
      μ[stoppedValue Y σ] = μ[Y 0] :=
    tendsto_nhds_unique hApproxIntegral_tendsto hApproxConst_tendsto
  have hRewriteM :
      stoppedValue (stoppedProcess M τ') σ = stoppedValue M σ :=
    stoppedValue_stoppedProcess_eq_stoppedValue_of_le hσ_le hσ_fin
  have hStoppedBound (ω : Ω) : |stoppedValue M σ ω| ≤ C := by
    rw [← hRewriteM]
    exact hC ((σ ω).untopA) ω
  have hSq_meas : AEStronglyMeasurable (fun ω ↦ (stoppedValue M σ ω) ^ 2) μ := by
    rw [← hRewriteM]
    let Q : NNReal → Ω → ℝ := fun t ω ↦ (stoppedProcess M τ' t ω) ^ 2
    have hQAdapted : Adapted ℱ Q := fun t ↦ (hOwner.stronglyMeasurable t).measurable.pow_const 2
    have hQCont (ω : Ω) : Continuous (fun t ↦ Q t ω) := by
      have hEq : (fun t ↦ Q t ω) = fun t ↦ Y t ω + stoppedProcess A τ' t ω := by
        funext t
        exact (sub_add_cancel _ _).symm
      rw [hEq]
      exact (hY.continuous ω).add (hSquareStopped.continuous ω)
    have hQMeas := measurable_stoppedValue
      (hQAdapted.stronglyAdapted.isStronglyProgressive_of_continuous hQCont) hσ
    exact (hQMeas.mono hσ.measurableSpace_le le_rfl).aestronglyMeasurable
  have hSq_int : Integrable (fun ω ↦ (stoppedValue M σ ω) ^ 2) μ := by
    refine Integrable.mono' (integrable_const (C ^ 2)) hSq_meas ?_
    filter_upwards with ω
    have hSqLe : (stoppedValue M σ ω) ^ 2 ≤ C ^ 2 := by
      exact (sq_le_sq.mpr (by simpa [abs_of_nonneg hC_nonneg] using hStoppedBound ω))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSqLe
  have hRewriteYσ :
      stoppedValue Y σ = fun ω ↦ (stoppedValue M σ ω) ^ 2 - stoppedValue A σ ω := by
    funext ω
    have hRewriteSq :=
      congrFun
        (stoppedValue_sq_sub_of_finiteStop
          (X := stoppedProcess M τ') (B := stoppedProcess A τ') (σ := σ) hσ_fin) ω
    have hRewriteM :
        stoppedValue (stoppedProcess M τ') σ = stoppedValue M σ :=
      stoppedValue_stoppedProcess_eq_stoppedValue_of_le
        (X := M) (σ := σ) (τ := τ') hσ_le hσ_fin
    have hRewriteA :
        stoppedValue (stoppedProcess A τ') σ = stoppedValue A σ :=
      stoppedValue_stoppedProcess_eq_stoppedValue_of_le
        (X := A) (σ := σ) (τ := τ') hσ_le hσ_fin
    simpa [Y, hRewriteM, hRewriteA] using hRewriteSq
  have hY0 :
      Y 0 = fun ω ↦ (M 0 ω) ^ 2 := by
    funext ω
    -- Proof comment: at time `0`, both stopped processes are unchanged and the bracket starts at
    -- `0`.
    simp only [Y, stoppedProcess_at_zero, hA.zero, Pi.zero_apply, sub_zero]
  have hDiffEq :
      μ[fun ω ↦ (stoppedValue M σ ω) ^ 2 - stoppedValue A σ ω] =
        μ[fun ω ↦ (M 0 ω) ^ 2] := by
    calc
      μ[fun ω ↦ (stoppedValue M σ ω) ^ 2 - stoppedValue A σ ω]
          = μ[stoppedValue Y σ] := by simp [hRewriteYσ]
      _ = μ[Y 0] := hCompensatedEq
      _ = μ[fun ω ↦ (M 0 ω) ^ 2] := by simp [hY0]
  have hSubEq :
      μ[fun ω ↦ (stoppedValue M σ ω) ^ 2] - μ[stoppedValue A σ] =
        μ[fun ω ↦ (M 0 ω) ^ 2] := by
    calc
      μ[fun ω ↦ (stoppedValue M σ ω) ^ 2] - μ[stoppedValue A σ]
          = μ[fun ω ↦ (stoppedValue M σ ω) ^ 2 - stoppedValue A σ ω] := by
              symm
              exact integral_sub' hSq_int hAσ
      _ = μ[fun ω ↦ (M 0 ω) ^ 2] := hDiffEq
  constructor
  · exact hSq_int
  · linarith

/-- Common bounded clocks give stopped martingales and a second-moment bound that also holds
after any further clipping of the clock. -/
private lemma exists_common_stopping_sequence
    (hM : IsContinuousLocalMartingaleUpTo ℱ μ τ M)
    (hτ₀ : IsStoppingTime ℱ τ₀) (hstrict : ∀ ω, τ₀ ω < τ ω)
    (hA : IsContinuousSquareVariationProcess ℱ μ M A)
    (hAτ₀ : Integrable (stoppedValue A τ₀) μ) :
    ∃ ρ : ℕ → Ω → ENNReal,
      (∀ n, IsStoppingTime ℱ (ρ n)) ∧
      (∀ n ω, ρ n ω ≤ ((n : NNReal) : ENNReal)) ∧
      (∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ρ n ω = τ₀ ω) ∧
      (∀ n, Martingale (stoppedProcess M (ρ n)) ℱ μ) ∧
      (∀ n, μ[stoppedValue M (ρ n)] = μ[M 0]) ∧
      ∀ n (χ : Ω → ENNReal), IsStoppingTime ℱ χ → (∀ ω, χ ω ≤ ρ n ω) →
        Integrable (fun ω ↦ (stoppedValue M χ ω) ^ 2) μ ∧
          μ[fun ω ↦ (stoppedValue M χ ω) ^ 2] ≤
            μ[fun ω ↦ (M 0 ω) ^ 2] + μ[stoppedValue A τ₀] := by
  let Y : NNReal → Ω → ℝ := fun t ω ↦ M t ω ^ 2 - A t ω
  have hY : IsContinuousLocalMartingale ℱ μ Y := hA.local_martingale_sq_sub
  obtain ⟨α, hα⟩ := hM.localizing_sequence
  obtain ⟨κ, hκ⟩ := hY.localizing_sequence
  obtain ⟨hκStop, _, hκMart⟩ := (isLocalizingSequence_iff ℱ μ Y κ).1 hκ
  let γ : ℕ → Ω → ENNReal := fun n ω ↦ min (min (τ₀ ω) (κ n ω)) (n : ENNReal)
  let ρ : ℕ → Ω → ENNReal := fun n ω ↦ min (γ n ω) (α n ω)
  have hγStop (n : ℕ) : IsStoppingTime ℱ (γ n) := by
    exact (hτ₀.min (hκStop n)).min_const (n : NNReal)
  have hγBound (n : ℕ) (ω : Ω) : γ n ω ≤ ((n : NNReal) : ENNReal) := by
    simpa [γ] using (min_le_right (min (τ₀ ω) (κ n ω)) (n : ENNReal))
  have hρStop (n : ℕ) : IsStoppingTime ℱ (ρ n) := (hγStop n).min (hα.2.1 n)
  have hρBound (n : ℕ) (ω : Ω) : ρ n ω ≤ ((n : NNReal) : ENNReal) :=
    (min_le_left _ _).trans (hγBound n ω)
  have hρLe (n : ℕ) (ω : Ω) : ρ n ω ≤ τ₀ ω :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hFin (ω : Ω) : τ₀ ω ≠ ∞ := ne_top_of_lt (hstrict ω)
  refine ⟨ρ, hρStop, hρBound, ?_, ?_, ?_, ?_⟩
  · have hαEventually := ae_eventually_le_localizingApprox_of_lt
      hα.stoppingTimeApproximationUpTo hstrict
    have hκEventually := ae_eventually_le_stoppingApprox_top_of_finite
      hκ.stoppingTimeApproximationUpTo hFin
    filter_upwards [hαEventually, hκEventually] with ω hαω hκω
    have hNat : ∀ᶠ n : ℕ in atTop, τ₀ ω < (n : ENNReal) :=
      ENNReal.tendsto_nat_nhds_top (Ioi_mem_nhds ((hstrict ω).trans_le le_top))
    filter_upwards [hαω, hκω, hNat] with n hαn hκn hnn
    simp [ρ, γ, min_eq_left hαn, min_eq_left hκn, min_eq_left hnn.le]
  · intro n
    have hMart := ContinuousOptionalStopping.martingale_stoppedProcess_of_martingale_of_boundedStoppingTime
      (hα.2.2.2 n).1 (continuous_stoppedProcess_of_continuous hM.continuous)
      (hγStop n) ⟨(n : NNReal), hγBound n⟩
    have hStopEq :
        stoppedProcess (stoppedProcess M (α n)) (γ n) = stoppedProcess M (ρ n) :=
      stoppedProcess_stoppedProcess'
    exact hStopEq ▸ hMart
  · intro n
    have hSample := integral_stoppedValue_eq_initial_of_bounded_stop (hα.2.2.2 n).1
      (continuous_stoppedProcess_of_continuous hM.continuous) (hρStop n) ⟨(n : NNReal), hρBound n⟩
    rw [stoppedValue_stoppedProcess_eq_stoppedValue_of_le
      (fun ω ↦ show ρ n ω ≤ α n ω from min_le_right _ _)
      (fun ω ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hρBound n ω))] at hSample
    simpa only [stoppedProcess_at_zero] using hSample
  · intro n χ hχ hχρ
    have hχBound (ω : Ω) := (hχρ ω).trans (hρBound n ω)
    have hχFin (ω : Ω) := ne_top_of_le_ne_top ENNReal.coe_ne_top (hχBound ω)
    have hχLe (ω : Ω) := (hχρ ω).trans (hρLe n ω)
    have hχκ (ω : Ω) : χ ω ≤ κ n ω :=
      (hχρ ω).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hAQ := integrable_stoppedValue_of_monotone_of_le hA.adapted hA.zero hA.monotone
      hA.continuous hχ hτ₀ hχLe hFin hAτ₀
    have hYMart := ContinuousOptionalStopping.martingale_stoppedProcess_of_martingale_of_boundedStoppingTime
      (hκMart n).1 (continuous_stoppedProcess_of_continuous hY.continuous) hχ ⟨(n : NNReal), hχBound⟩
    have hYStopEq := stoppedValue_stoppedProcess_eq_stoppedValue_of_le (X := Y) hχκ hχFin
    have hYInt : Integrable (stoppedValue Y χ) μ := by
      rw [← hYStopEq, stoppedValue_eq_stoppedProcess_of_le_const hχBound]
      exact hYMart.integrable n
    have hYIntegral := integral_stoppedValue_eq_initial_of_bounded_stop (hκMart n).1
      (continuous_stoppedProcess_of_continuous hY.continuous) hχ ⟨(n : NNReal), hχBound⟩
    rw [hYStopEq] at hYIntegral
    have hYEq : stoppedValue Y χ =
        fun ω ↦ (stoppedValue M χ ω) ^ 2 - stoppedValue A χ ω :=
      stoppedValue_sq_sub_of_finiteStop hχFin
    have hSqEq : (fun ω ↦ (stoppedValue M χ ω) ^ 2) =
        fun ω ↦ stoppedValue Y χ ω + stoppedValue A χ ω := by
      funext ω
      rw [hYEq]
      exact (sub_add_cancel _ _).symm
    rw [hSqEq, integral_add hYInt hAQ]
    have hInitial : (stoppedProcess Y (κ n)) 0 = fun ω ↦ (M 0 ω) ^ 2 := by
      rw [stoppedProcess_at_zero]
      simp only [Y, hA.zero, Pi.zero_apply, sub_zero]
    rw [hYIntegral, hInitial]
    exact ⟨hYInt.add hAQ, add_le_add le_rfl
      (integral_stoppedValue_le_of_monotone_of_le hA.monotone hχLe hFin hAQ hAτ₀)⟩

/-- A continuous local martingale stopped pointwise strictly before its terminal clock has
its initial expectation if its square variation at the earlier clock is integrable. -/
theorem integral_stoppedValue_eq_initial_of_squareVariation
    (hM : IsContinuousLocalMartingaleUpTo ℱ μ τ M)
    (_hτ : IsStoppingTime ℱ τ) (hτ₀ : IsStoppingTime ℱ τ₀) (hτ₀_lt : ∀ ω, τ₀ ω < τ ω)
    (hA : IsContinuousSquareVariationProcess ℱ μ M A)
    (hAτ₀ : Integrable (stoppedValue A τ₀) μ) :
    μ[stoppedValue M τ₀] = μ[M 0] := by
  obtain ⟨ρ, hStop, hBound, hRelease, hMart, hExpectation, hMoment⟩ :=
    exists_common_stopping_sequence hM hτ₀ hτ₀_lt hA hAτ₀
  have hMeas (n : ℕ) : AEStronglyMeasurable (stoppedValue M (ρ n)) μ := by
    rw [stoppedValue_eq_stoppedProcess_of_le_const (hBound n)]
    exact (hMart n).integrable n |>.aestronglyMeasurable
  have hLimit : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue M (ρ n) ω) atTop
      (𝓝 (stoppedValue M τ₀ ω)) := by
    filter_upwards [hRelease] with ω hω
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hω] with n hn
    simp only [stoppedValue, hn]
  have hNonneg : 0 ≤ μ[fun ω ↦ (M 0 ω) ^ 2] + μ[stoppedValue A τ₀] :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg (stoppedValue_nonneg_of_monotone_zero hA.zero hA.monotone))
  have hUI := uniformIntegrable_one_of_integrable_sq_bdd hMeas
    (fun n ↦ (hMoment n (ρ n) (hStop n) (fun _ ↦ le_rfl)).1) hNonneg
    (fun n ↦ (hMoment n (ρ n) (hStop n) (fun _ ↦ le_rfl)).2)
  have hInt := tendsto_integral_of_uniformIntegrable_of_tendsto_ae hMeas hUI hLimit
  simp only [hExpectation] at hInt
  exact tendsto_nhds_unique hInt tendsto_const_nhds

/-- Stopping a continuous local martingale pointwise strictly before its terminal clock gives
a martingale with uniformly bounded L² seminorms if the initial value is in L² and the
square variation at the earlier clock is integrable. -/
theorem stoppedProcess_martingale_and_l2_bounded_of_squareVariation
    (hM : IsContinuousLocalMartingaleUpTo ℱ μ τ M)
    (_hτ : IsStoppingTime ℱ τ) (hτ₀ : IsStoppingTime ℱ τ₀) (hτ₀_lt : ∀ ω, τ₀ ω < τ ω)
    (hA : IsContinuousSquareVariationProcess ℱ μ M A)
    (hAτ₀ : Integrable (stoppedValue A τ₀) μ)
    (_hM0_sq : MemLp (M 0) 2 μ) :
    Martingale (stoppedProcess M τ₀) ℱ μ ∧
      ∃ C : NNReal, ∀ t : NNReal, eLpNorm (stoppedProcess M τ₀ t) 2 μ ≤ C := by
  obtain ⟨ρ, hStop, _, hRelease, hApproxMart, _, hMoment⟩ :=
    exists_common_stopping_sequence hM hτ₀ hτ₀_lt hA hAτ₀
  have hApproxSlice_tendsto (t : NNReal) :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedProcess M (ρ n) t ω) atTop
        (𝓝 (stoppedProcess M τ₀ t ω)) := by
    filter_upwards [hRelease] with ω hω
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hω] with n hn
    simp only [stoppedProcess, hn]
  have hApproxSlice_meas (n : ℕ) (t : NNReal) :=
    ((hApproxMart n).integrable t).aestronglyMeasurable
  have hApproxSlice_sq (n : ℕ) (t : NNReal) :
      Integrable (fun ω ↦ (stoppedProcess M (ρ n) t ω) ^ 2) μ ∧
        μ[fun ω ↦ (stoppedProcess M (ρ n) t ω) ^ 2] ≤
          μ[fun ω ↦ (M 0 ω) ^ 2] + μ[stoppedValue A τ₀] := by
    have hClipped :
        stoppedValue M (fun ω ↦ min (ρ n ω) (t : ENNReal)) =
          stoppedProcess M (ρ n) t :=
      stoppedValue_min_const_eq_stoppedProcess
    rw [← hClipped]
    exact hMoment n (fun ω ↦ min (ρ n ω) (t : ENNReal)) ((hStop n).min_const t)
      (fun ω ↦ min_le_left _ _)
  let B : ℝ := μ[fun ω ↦ (M 0 ω) ^ 2] + μ[stoppedValue A τ₀]
  have hB_nonneg : 0 ≤ B :=
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg (stoppedValue_nonneg_of_monotone_zero hA.zero hA.monotone))
  have hApproxSlice_UI :
      ∀ t : NNReal, UniformIntegrable (fun n : ℕ ↦ stoppedProcess M (ρ n) t) 1 μ := by
    intro t
    -- Proof comment: the common second-moment estimate for the localized slices upgrades to
    -- uniform integrability in `L¹`.
    exact uniformIntegrable_one_of_integrable_sq_bdd
      (μ := μ) (f := fun n : ℕ ↦ stoppedProcess M (ρ n) t)
      (fun n ↦ hApproxSlice_meas n t) (fun n ↦ (hApproxSlice_sq n t).1)
      hB_nonneg (fun n ↦ by simpa [B] using (hApproxSlice_sq n t).2)
  have hStoppedSlice_integrable :
      ∀ t : NNReal, Integrable (stoppedProcess M τ₀ t) μ := by
    intro t
    -- Proof comment: the exact slice is the almost-sure limit of a uniformly integrable family.
    exact (hApproxSlice_UI t).integrable_of_ae_tendsto (hApproxSlice_tendsto t)
  have hApproxSlice_tendsto_L1 :
      ∀ t : NNReal,
        Tendsto
          (fun n ↦
            eLpNorm
              (fun ω ↦ stoppedProcess M (ρ n) t ω - stoppedProcess M τ₀ t ω)
              1 μ)
          atTop (𝓝 0) := by
    intro t
    -- Proof comment: fixed-time almost-sure convergence plus uniform integrability gives `L¹`
    -- convergence of the localized slices to the exact stopped slice.
    exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
      (fun n ↦ hApproxSlice_meas n t)
      (memLp_one_iff_integrable.2 (hStoppedSlice_integrable t))
      (hApproxSlice_UI t).unifIntegrable (hApproxSlice_tendsto t)
  have hStoppedSetIntegralEq :
      ∀ ⦃s t : NNReal⦄, s ≤ t → ∀ ⦃u : Set Ω⦄, MeasurableSet[ℱ s] u →
        ∫ ω in u, stoppedProcess M τ₀ s ω ∂μ =
          ∫ ω in u, stoppedProcess M τ₀ t ω ∂μ := by
    intro s t hst u hu
    have hLimit_s :
        Tendsto (fun n ↦ ∫ ω in u, stoppedProcess M (ρ n) s ω ∂μ) atTop
          (𝓝 (∫ ω in u, stoppedProcess M τ₀ s ω ∂μ)) :=
      tendsto_restrictedIntegral_of_tendsto_L1
        (μ := μ) (s := u) (hStoppedSlice_integrable s)
        (fun n ↦ (hApproxMart n).integrable s) (hApproxSlice_tendsto_L1 s)
    have hLimit_t :
        Tendsto (fun n ↦ ∫ ω in u, stoppedProcess M (ρ n) t ω ∂μ) atTop
          (𝓝 (∫ ω in u, stoppedProcess M τ₀ t ω ∂μ)) :=
      tendsto_restrictedIntegral_of_tendsto_L1
        (μ := μ) (s := u) (hStoppedSlice_integrable t)
        (fun n ↦ (hApproxMart n).integrable t) (hApproxSlice_tendsto_L1 t)
    have hEqSeq :
        ∀ n, ∫ ω in u, stoppedProcess M (ρ n) s ω ∂μ =
          ∫ ω in u, stoppedProcess M (ρ n) t ω ∂μ := by
      intro n
      simpa using (hApproxMart n).setIntegral_eq hst hu
    have hLimit_t' :
        Tendsto (fun n ↦ ∫ ω in u, stoppedProcess M (ρ n) s ω ∂μ) atTop
          (𝓝 (∫ ω in u, stoppedProcess M τ₀ t ω ∂μ)) := by
      exact Tendsto.congr' (Filter.Eventually.of_forall fun n ↦ (hEqSeq n).symm) hLimit_t
    -- Proof comment: the restricted-integral martingale identity for each localized owner passes
    -- to the limit because both fixed-time slice families converge in `L¹`.
    exact tendsto_nhds_unique hLimit_s hLimit_t'
  have hStrongStopped : StronglyAdapted ℱ (stoppedProcess M τ₀) :=
    hM.adapted.stronglyAdapted.stoppedProcess hM.continuous hτ₀
  have hStoppedMart : Martingale (stoppedProcess M τ₀) ℱ μ := by
    refine ⟨hStrongStopped, ?_⟩
    intro s t hst
    -- Proof comment: identify the conditional expectation at time `s` by the equality of all
    -- restricted integrals over `ℱ s`.
    symm
    exact ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hStoppedSlice_integrable t)
      (fun u _ _ ↦ (hStoppedSlice_integrable s).integrableOn)
      (fun u hu _ ↦ hStoppedSetIntegralEq hst hu)
      ((hStrongStopped s).aestronglyMeasurable)
  let C : NNReal := (Real.sqrt B).toNNReal
  have hBound (n : ℕ) (t : NNReal) : eLpNorm (stoppedProcess M (ρ n) t) 2 μ ≤ C := by
    have hLp := (memLp_two_iff_integrable_sq (hApproxSlice_meas n t)).2
      (hApproxSlice_sq n t).1
    simpa only [C, ENNReal.ofReal] using eLpNorm_two_le_of_integral_sq_le μ hLp (hApproxSlice_sq n t).2
  refine ⟨hStoppedMart, C, fun t ↦ ?_⟩
  exact MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto
    (Filter.Eventually.of_forall fun n ↦ hBound n t)
    (fun n ↦ hApproxSlice_meas n t) (hStoppedSlice_integrable t).aestronglyMeasurable
    (hApproxSlice_tendsto t)

end ProbabilityTheory
