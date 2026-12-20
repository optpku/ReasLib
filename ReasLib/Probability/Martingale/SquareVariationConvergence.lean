/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.LimitProcess
public import ReasLib.Probability.Martingale.StoppedSquareVariation
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE
import Mathlib.Probability.Martingale.BorelCantelli
import ReasLib.MeasureTheory.Integral.LIntegral
import ReasLib.Probability.Martingale.Convergence
import ReasLib.MeasureTheory.Function.L2
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Almost sure martingale convergence from square variation

A real discrete-time martingale with square-integrable stages converges almost
surely to its filtration limit when its predictable square variation is bounded
along almost every path. The proof stops the martingale at square-variation
thresholds to obtain square-integrable limits for the localized processes.

When the increments are uniformly bounded almost surely, convergence, boundedness
above, boundedness below, and boundedness of the square variation are equivalent
along almost every path.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

open Filter ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace MeasureTheory.Martingale

universe u

section

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- The martingale stopped at the threshold `K` has uniformly bounded
second moments. -/
private lemma localizedSecondMomentBound
    (hX : Martingale X ℱ μ) (hX2 : ∀ n, MemLp (X n) 2 μ) (K : ℕ) :
    ∃ C : ℝ,
      ∀ n, μ[fun ω ↦
        (stoppedProcess X (squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K) n ω) ^ 2] ≤ C := by
  have hXsq (n : ℕ) : Integrable (fun ω ↦ X n ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq (hX2 n).aestronglyMeasurable).1 (hX2 n)
  let τK : Ω → ℕ∞ := squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K
  have hτK : IsStoppingTime ℱ τK :=
    isStoppingTime_squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K
  have hSquareVariation_int :
      ∀ n, Integrable (⟨X⟩[ℱ, μ] n) μ :=
    ProbabilityTheory.integrable_squareVariation hX hXsq
  refine ⟨2 * K + 2 * μ[fun ω ↦ X 0 ω ^ 2], fun n ↦ ?_⟩
  let τKn : Ω → ℕ := truncateStoppingTimeToNat τK n
  have hτKn : IsStoppingTime ℱ (fun ω ↦ (τKn ω : ℕ∞)) := by
    -- Proof comment: the bounded truncation is exactly `min τK n` viewed as an `ℕ∞`-valued stop.
    dsimp only [τKn]
    rw [coe_truncateStoppingTimeToNat_eq_min]
    have hOrder : (fun ω ↦ min (n : ℕ∞) (τK ω)) =
        fun ω ↦ min (τK ω) (n : ℕ∞) := funext fun _ ↦ min_comm _ _
    rw [hOrder]
    exact hτK.min_const n
  have hτKn_le : ∀ ω, (τKn ω : ℕ∞) ≤ n := by
    intro ω
    have hcast := congrFun (coe_truncateStoppingTimeToNat_eq_min (τ := τK) n) ω
    rw [hcast]
    exact min_le_left (n : ℕ∞) (τK ω)
  have hStoppedSquareVariation_int :
      Integrable (stoppedValue (⟨X⟩[ℱ, μ]) (fun ω ↦ (τKn ω : ℕ∞))) μ := by
    exact integrable_stoppedValue ℕ hτKn hSquareVariation_int hτKn_le
  have hStoppedSquareVariation_int' :
      Integrable (stoppedProcess (⟨X⟩[ℱ, μ]) τK n) μ := by
    simpa [τKn, stoppedValue_truncateStoppingTimeToNat_eq_stoppedProcess] using
      hStoppedSquareVariation_int
  have hCenteredEq :
      μ[fun ω ↦ (stoppedProcess X τK n ω - X 0 ω) ^ 2] =
        μ[stoppedProcess (⟨X⟩[ℱ, μ]) τK n] := by
    -- Proof comment: the finite truncation theorem applies to `τKn`, and the transport bridge
    -- rewrites both stopped values back to the canonical stopped process.
    simpa [τK, τKn, stoppedValue_truncateStoppingTimeToNat_eq_stoppedProcess] using
      (MeasureTheory.Martingale.integral_stopped_sq_sub_eq_squareVariation_of_integrable
        (τ := τKn) (hX := hX) (hXsq := hXsq) (hτ := hτKn)
        (hSquareVariationτ := hStoppedSquareVariation_int))
  have hStoppedSquareVariation_le :
      μ[stoppedProcess (⟨X⟩[ℱ, μ]) τK n] ≤ (K : ℝ) := by
    have hBound :
        stoppedProcess (⟨X⟩[ℱ, μ]) τK n ≤ᵐ[μ] fun _ ↦ (K : ℝ) :=
      Filter.Eventually.of_forall
        (stoppedSquareVariation_le_threshold (X := X) (ℱ := ℱ) (μ := μ) K n)
    calc
      μ[stoppedProcess (⟨X⟩[ℱ, μ]) τK n] ≤ μ[fun _ : Ω ↦ (K : ℝ)] := by
        exact integral_mono_ae hStoppedSquareVariation_int' (integrable_const (K : ℝ)) hBound
      _ = (K : ℝ) := by simp
  have hCentered_le :
      μ[fun ω ↦ (stoppedProcess X τK n ω - X 0 ω) ^ 2] ≤ (K : ℝ) := by
    calc
      μ[fun ω ↦ (stoppedProcess X τK n ω - X 0 ω) ^ 2] =
          μ[stoppedProcess (⟨X⟩[ℱ, μ]) τK n] := hCenteredEq
      _ ≤ (K : ℝ) := hStoppedSquareVariation_le
  have hStopped_memLp : MemLp (stoppedProcess X τK n) 2 μ :=
    memLp_stoppedProcess hτK hX2 n
  have hStopped_sq_int :
      Integrable (fun ω ↦ (stoppedProcess X τK n ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hStopped_memLp.aestronglyMeasurable).1 hStopped_memLp
  have hCentered_memLp :
      MemLp (fun ω ↦ stoppedProcess X τK n ω - X 0 ω) 2 μ :=
    hStopped_memLp.sub (hX2 0)
  have hCentered_sq_int :
      Integrable (fun ω ↦ (stoppedProcess X τK n ω - X 0 ω) ^ 2) μ :=
    (memLp_two_iff_integrable_sq hCentered_memLp.aestronglyMeasurable).1 hCentered_memLp
  have hMajorized :
      ∀ᵐ ω ∂μ,
        (stoppedProcess X τK n ω) ^ 2 ≤
          (2 : ℝ) * (stoppedProcess X τK n ω - X 0 ω) ^ 2 +
            (2 : ℝ) * (X 0 ω) ^ 2 := by
    -- Proof comment: expand `stoppedProcess X = (stoppedProcess X - X 0) + X 0` and apply the
    -- elementary inequality `(a + b)^2 ≤ 2 a^2 + 2 b^2`.
    filter_upwards [] with ω
    let a : ℝ := stoppedProcess X τK n ω - X 0 ω
    let b : ℝ := X 0 ω
    have hab :
        (a + b) ^ 2 ≤ (2 : ℝ) * a ^ 2 + (2 : ℝ) * b ^ 2 := by
      nlinarith [sq_nonneg (a - b)]
    simpa [a, b, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hab
  have hUpper_int :
      Integrable
        (fun ω ↦
          (2 : ℝ) * (stoppedProcess X τK n ω - X 0 ω) ^ 2 +
            (2 : ℝ) * (X 0 ω) ^ 2) μ := by
    exact (hCentered_sq_int.const_mul (2 : ℝ)).add ((hXsq 0).const_mul (2 : ℝ))
  calc
    μ[fun ω ↦ (stoppedProcess X τK n ω) ^ 2]
        ≤ μ[fun ω ↦
            (2 : ℝ) * (stoppedProcess X τK n ω - X 0 ω) ^ 2 +
              (2 : ℝ) * (X 0 ω) ^ 2] := by
          exact integral_mono_ae hStopped_sq_int hUpper_int hMajorized
    _ = (2 : ℝ) * μ[fun ω ↦ (stoppedProcess X τK n ω - X 0 ω) ^ 2] +
          (2 : ℝ) * μ[fun ω ↦ (X 0 ω) ^ 2] := by
          rw [integral_add (hCentered_sq_int.const_mul (2 : ℝ)) ((hXsq 0).const_mul (2 : ℝ)),
            integral_const_mul, integral_const_mul]
    _ ≤ (2 : ℝ) * K + (2 : ℝ) * μ[fun ω ↦ (X 0 ω) ^ 2] := by
          linarith

/-- Every threshold-localized martingale converges almost surely. -/
private lemma localizedAeTendstoExists
    (hX : Martingale X ℱ μ) (hX2 : ∀ n, MemLp (X n) 2 μ) (K : ℕ) :
    ∀ᵐ ω ∂μ, ∃ c,
      Tendsto
        (fun n ↦ stoppedProcess X
          (squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K) n ω)
        atTop (𝓝 c) := by
  let τK : Ω → ℕ∞ := squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K
  have hτK : IsStoppingTime ℱ τK :=
    isStoppingTime_squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K
  have hStoppedMartingale : Martingale (stoppedProcess X τK) ℱ μ := by
    -- Proof comment: the stopped process is a martingale because both the submartingale and
    -- supermartingale halves are preserved under stopping.
    rw [martingale_iff]
    refine ⟨?_, hX.submartingale.stoppedProcess hτK⟩
    have hStoppedNegSub : Submartingale (stoppedProcess (-X) τK) ℱ μ :=
      hX.neg.submartingale.stoppedProcess hτK
    have hStoppedNegEq : stoppedProcess (-X) τK = -(stoppedProcess X τK) := by
      funext n ω
      simp [stoppedProcess]
    simpa [hStoppedNegEq] using hStoppedNegSub.neg
  obtain ⟨C, hC⟩ :=
    localizedSecondMomentBound (X := X) (ℱ := ℱ) (μ := μ) hX hX2 K
  have hp : 1 < (2 : ℝ) := by
    norm_num
  have hLpBound : ∃ R : NNReal, ∀ n, eLpNorm (stoppedProcess X τK n) 2 μ ≤ R := by
    refine ⟨(Real.sqrt (max C 0)).toNNReal, fun n ↦ ?_⟩
    simpa only [ENNReal.ofReal] using
      (eLpNorm_two_le_of_integral_sq_le μ (memLp_stoppedProcess hτK hX2 n)
        (le_trans (hC n) (le_max_left C 0)))
  have hLpBound' :
      ∃ R : NNReal, ∀ n, eLpNorm (stoppedProcess X τK n) (ENNReal.ofReal (2 : ℝ)) μ ≤ R := by
    simpa using hLpBound
  obtain ⟨_, _, hAe, _⟩ :=
    martingale_convergence_to_memLp_limitProcess_of_lp_bounded
      (X := stoppedProcess X τK) (ℱ := ℱ) (μ := μ) (p := 2) hStoppedMartingale hp hLpBound'
  filter_upwards [hAe] with ω hω
  exact ⟨ℱ.limitProcess (stoppedProcess X τK) μ ω, hω⟩

/-- Almost-sure boundedness of the canonical square variation implies
pathwise convergence of the martingale. -/
private lemma ae_exists_limit_of_ae_bddAboveSquareVariation
    (hX : Martingale X ℱ μ) (hX2 : ∀ n, MemLp (X n) 2 μ)
    (h_bddSquareVariation : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω)) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) := by
  have hLocalized :
      ∀ᵐ ω ∂μ,
        ∀ K : ℕ, ∃ c,
          Tendsto
            (fun n ↦ stoppedProcess X
              (squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K) n ω)
            atTop (𝓝 c) := by
    rw [ae_all_iff]
    intro K
    exact localizedAeTendstoExists (X := X) (ℱ := ℱ) (μ := μ) hX hX2 K
  filter_upwards [hLocalized, h_bddSquareVariation] with ω hLocalizedω hBddω
  obtain ⟨a, ha⟩ := hBddω
  obtain ⟨K, hK⟩ := exists_nat_gt a
  have hHitTop :
      squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K ω = ⊤ := by
    -- Proof comment: choosing `K` above the pathwise square-variation bound means the threshold
    -- is never reached, so the hitting time is infinite on this sample path.
    refine (hittingAfter_eq_top_iff
      (u := fun n ω ↦ ⟨X⟩[ℱ, μ] (n + 1) ω)
      (s := Set.Ici (K : ℝ)) (n := 0) (ω := ω)).2 ?_
    intro j _
    have hja : ⟨X⟩[ℱ, μ] (j + 1) ω ≤ a := by
      exact ha ⟨j + 1, rfl⟩
    have hjK : ⟨X⟩[ℱ, μ] (j + 1) ω < K := lt_of_le_of_lt hja hK
    simpa [Set.mem_Ici, not_le] using hjK
  obtain ⟨c, hc⟩ := hLocalizedω K
  refine ⟨c, ?_⟩
  -- Proof comment: once the hitting time is `⊤`, the stopped process agrees pointwise with `X`.
  have hStoppedEq :
      (fun n ↦
        stoppedProcess X (squareVariationHit (X := X) (ℱ := ℱ) (μ := μ) K) n ω) =
        fun n ↦ X n ω := by
    funext n
    exact stoppedProcess_eq_of_le (ω := ω) (i := n) <|
      by
        rw [hHitTop]
        exact le_top
  simpa [hStoppedEq] using hc

omit [IsProbabilityMeasure μ] in
/-- The existence-of-limit event is measurable on the terminal
σ-algebra, so a `μ`-a.e. existence statement transfers to the trimmed measure on `⨆ n, ℱ n`. -/
private lemma ae_exists_limit_trim_of_ae_exists_limit
    (hX : Martingale X ℱ μ)
    (hAe : ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) :
    ∀ᵐ ω ∂μ.trim (iSup_le ℱ.le),
      ∃ c, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) := by
  have hMeas : MeasurableSet[⨆ n, ℱ n] {ω | ∃ c, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)} :=
    @StronglyMeasurable.measurableSet_exists_tendsto ℕ Ω ℝ (⨆ n, ℱ n) _ _ atTop _ X _
      fun n ↦ (hX.stronglyMeasurable n).mono (le_iSup ℱ n)
  rw [ae_iff]
  exact (trim_measurableSet_eq (iSup_le ℱ.le) hMeas.compl).trans (ae_iff.mp hAe)

/-- A real discrete-time martingale on a probability space with square-integrable stages
converges almost surely to its canonical filtration limit process if its square variation is
bounded above along almost every path. -/
public theorem ae_tendsto_limitProcess_of_bddAbove_squareVariation
    (hX : Martingale X ℱ μ) (hX2 : ∀ n, MemLp (X n) 2 μ)
    (h_bddSquareVariation : ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
  classical
  suffices
      ∃ g, StronglyMeasurable[⨆ n, ℱ n] g ∧
        ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (g ω)) by
    -- Proof comment: once a terminal-filtration measurable limit is available, the owner API
    -- identifies it with `ℱ.limitProcess X μ`.
    exact (show ℱ.HasLimitProcess X μ from this).ae_tendsto_limitProcess
  set g' : Ω → ℝ := fun ω ↦
    if h : ∃ c, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) then h.choose else 0
  have hle : (⨆ n, ℱ n) ≤ ‹MeasurableSpace Ω› := iSup_le ℱ.le
  have hAe :
      ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) :=
    ae_exists_limit_of_ae_bddAboveSquareVariation
      (X := X) (ℱ := ℱ) (μ := μ) hX hX2 h_bddSquareVariation
  have hg' : ∀ᵐ ω ∂μ.trim hle, Tendsto (fun n ↦ X n ω) atTop (𝓝 (g' ω)) := by
    -- Proof comment: on the trimmed full-measure existence event, `g'` picks the pathwise limit.
    filter_upwards [ae_exists_limit_trim_of_ae_exists_limit
      (X := X) (ℱ := ℱ) (μ := μ) hX hAe] with ω hω
    simp_rw [g', dite_eq_left hω]
    exact hω.choose_spec
  have hg'm : AEStronglyMeasurable[⨆ n, ℱ n] g' (μ.trim hle) :=
    (@aemeasurable_of_tendsto_metrizable_ae' _ _ (⨆ n, ℱ n) _ _ _ _ _ _ _
      (fun n =>
        ((hX.stronglyMeasurable n).measurable.mono
          (le_sSup ⟨n, rfl⟩ : ℱ n ≤ ⨆ n, ℱ n) le_rfl).aemeasurable) hg').aestronglyMeasurable
  obtain ⟨g, hgm, hae⟩ := hg'm
  have hg : ∀ᵐ ω ∂μ.trim hle, Tendsto (fun n ↦ X n ω) atTop (𝓝 (g ω)) := by
    -- Proof comment: replace the a.e.-measurable selector `g'` by a strongly measurable version.
    filter_upwards [hae, hg'] with ω hω hg'ω
    exact hω ▸ hg'ω
  exact ⟨g, hgm, measure_eq_zero_of_trim_eq_zero hle hg⟩

end

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- The first time the centered path reaches absolute value at least `K`, with
value `⊤` if there is no such time. -/
private noncomputable def centeredAbsHitTime (X : ℕ → Ω → ℝ) (K : ℕ) : Ω → ℕ∞ :=
  leastGE (fun n ω ↦ |centeredProcess X n ω|) K

/-- For a real martingale with almost surely uniformly bounded increments on a
probability space, the centered path converges almost surely wherever its square variation is
bounded above. -/
private lemma ae_exists_tendsto_of_bddAbove_centeredSquareVariation [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R) :
    ∀ᵐ ω ∂μ,
      BddAbove (Set.range fun n ↦ ⟨centeredProcess X⟩[ℱ, μ] n ω) →
        ∃ c, Tendsto (fun n ↦ centeredProcess X n ω) atTop (𝓝 c) := by
  have hLocalized :
      ∀ᵐ ω ∂μ, ∀ K : ℕ, ∃ c,
        Tendsto
          (fun n ↦ stoppedProcess (centeredProcess X)
            (squareVariationHit (X := centeredProcess X) (ℱ := ℱ) (μ := μ) K) n ω)
          atTop (𝓝 c) := by
    exact ae_all_iff.2 fun K ↦
      localizedAeTendstoExists hX.centered (hX.memLp_two_centered_of_bdd_difference hbdd) K
  filter_upwards [hLocalized] with ω hLocalizedω hBddω
  obtain ⟨a, ha⟩ := hBddω
  obtain ⟨K, hK⟩ := exists_nat_gt a
  have hHitTop :
      squareVariationHit (X := centeredProcess X) (ℱ := ℱ) (μ := μ) K ω = ⊤ := by
    -- choosing `K` above the pointwise square-variation bound forces the hitting
    -- time to be infinite on this sample path.
    refine (hittingAfter_eq_top_iff
      (u := fun n ω ↦ ⟨centeredProcess X⟩[ℱ, μ] (n + 1) ω)
      (s := Set.Ici (K : ℝ)) (n := 0) (ω := ω)).2 ?_
    intro j _
    have hja : ⟨centeredProcess X⟩[ℱ, μ] (j + 1) ω ≤ a := by
      exact ha ⟨j + 1, rfl⟩
    have hjK : ⟨centeredProcess X⟩[ℱ, μ] (j + 1) ω < K := lt_of_le_of_lt hja hK
    simpa [squareVariationHit, Set.mem_Ici, not_le] using hjK
  obtain ⟨c, hc⟩ := hLocalizedω K
  refine ⟨c, ?_⟩
  have hStoppedEq :
      (fun n ↦
        stoppedProcess (centeredProcess X)
          (squareVariationHit (X := centeredProcess X) (ℱ := ℱ) (μ := μ) K) n ω) =
        fun n ↦ centeredProcess X n ω := by
    -- once the threshold is never hit, the stopped path is the original centered
    -- path at every deterministic time.
    funext n
    exact stoppedProcess_eq_of_le (u := centeredProcess X)
      (τ := squareVariationHit (X := centeredProcess X) (ℱ := ℱ) (μ := μ) K)
      (ω := ω) (i := n) <| by
        rw [hHitTop]
        exact le_top
  simpa [hStoppedEq] using hc

/-- If the increments are almost surely bounded in absolute value by `R`, the
centered process stopped at its first absolute-value hit of level `K` is bounded in absolute
value by `K + R` almost surely at each time. -/
private lemma stoppedCentered_abs_le_of_centeredAbsHit [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ]
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R)
    (K n : ℕ) :
    ∀ᵐ ω ∂μ,
      |stoppedProcess (centeredProcess X) (centeredAbsHitTime X K) n ω| ≤ (K : ℝ) + R := by
  have hAbsBdd :
      ∀ᵐ ω ∂μ, ∀ i : ℕ,
        |(|centeredProcess X (i + 1) ω| - |centeredProcess X i ω|)| ≤ R := by
    -- the absolute-value process inherits the same increment envelope by the
    -- reverse triangle inequality.
    filter_upwards [hbdd] with ω hω i
    calc
      |(|centeredProcess X (i + 1) ω| - |centeredProcess X i ω|)| ≤
          |centeredProcess X (i + 1) ω - centeredProcess X i ω| := by
            simpa [Real.dist_eq] using
              (abs_abs_sub_abs_le_abs_sub (centeredProcess X (i + 1) ω) (centeredProcess X i ω))
      _ = |X (i + 1) ω - X i ω| := by
            simpa using congrArg abs (congrFun (centeredProcess_sub_eq X i) ω)
      _ ≤ R := hω i
  have hStoppedAbs :
      ∀ᵐ ω ∂μ,
        stoppedProcess (fun k ω ↦ |centeredProcess X k ω|) (centeredAbsHitTime X K) n ω ≤
          (K : ℝ) + R := by
    -- apply the generic one-step overshoot control to the absolute-value process.
    simpa [centeredAbsHitTime] using!
      (stoppedAbove_le (f := fun k ω ↦ |centeredProcess X k ω|) (μ := μ)
        (r := (K : ℝ)) (R := R)
        (show 0 ≤ (K : ℝ) by exact_mod_cast Nat.zero_le K)
        (by
          ext ω
          simp [centeredProcess])
        hAbsBdd n)
  simpa only [stoppedProcess_comp (u := centeredProcess X)
    (τ := centeredAbsHitTime X K) abs] using hStoppedAbs

/-- For a real martingale on a probability space with increments bounded by `R`
almost surely, the expected square variation of the centered process stopped at its first
absolute-value hit of level `K` is at most `(K + R)^2` at every time. -/
private lemma centeredStoppedSquareVariation_expectation_le [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R)
    (K n : ℕ) :
    μ[stoppedProcess (⟨centeredProcess X⟩[ℱ, μ]) (centeredAbsHitTime X K) n] ≤
      ((K : ℝ) + R) ^ 2 := by
  let Y : ℕ → Ω → ℝ := centeredProcess X
  let τK : Ω → ℕ∞ := centeredAbsHitTime X K
  let Z : ℕ → Ω → ℝ := stoppedProcess Y τK
  have hY : Martingale Y ℱ μ := Martingale.centered (μ := μ) (ℱ := ℱ) hX
  have hYsq : ∀ k, Integrable (fun ω ↦ (Y k ω) ^ 2) μ := by
    intro k
    -- each centered deterministic-time stage lies in `L²`.
    exact (memLp_two_iff_integrable_sq
      (((hY.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)).1
      (Martingale.memLp_two_centered_of_bdd_difference (μ := μ) (ℱ := ℱ) hX hbdd k)
  have hτK :
      IsStoppingTime ℱ τK := by
    have hAbsStronglyAdapted : StronglyAdapted ℱ (fun k ω ↦ |Y k ω|) := by
      intro k
      simpa [Real.norm_eq_abs] using (hY.stronglyAdapted k).norm
    -- the first absolute-value threshold hit is a stopping time.
    simpa [τK, Y, centeredAbsHitTime, Real.norm_eq_abs] using
      (hAbsStronglyAdapted.isStoppingTime_leastGE (K : ℝ))
  have hZ : Martingale Z ℱ μ := by
    -- stopping preserves both the submartingale and supermartingale halves.
    rw [martingale_iff]
    refine ⟨?_, hY.submartingale.stoppedProcess hτK⟩
    have hStoppedNegSub : Submartingale (stoppedProcess (-Y) τK) ℱ μ :=
      hY.neg.submartingale.stoppedProcess hτK
    have hStoppedNegEq : stoppedProcess (-Y) τK = -Z := by
      funext k ω
      simp [Z, Y, stoppedProcess]
    simpa [hStoppedNegEq] using hStoppedNegSub.neg
  have hZmemLp : ∀ k, MemLp (Z k) 2 μ := by
    intro k
    refine MemLp.of_bound (((hZ.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)
      ((K : ℝ) + R) ?_
    simpa [Z, Real.norm_eq_abs] using
      stoppedCentered_abs_le_of_centeredAbsHit (μ := μ) (ℱ := ℱ) hbdd K k
  have hZsq : ∀ k, Integrable (fun ω ↦ (Z k ω) ^ 2) μ := by
    intro k
    exact (memLp_two_iff_integrable_sq
      (((hZ.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)).1 (hZmemLp k)
  have hBracketEq :
      ⟨Z⟩[ℱ, μ] n =ᵐ[μ] stoppedProcess (⟨Y⟩[ℱ, μ]) τK n := by
    -- Stopping commutes with square variation.
    simpa [Z, Y] using squareVariation_stoppedProcess_ae_eq (μ := μ) (ℱ := ℱ) hYsq τK hτK n
  have hBracketInt : Integrable (⟨Z⟩[ℱ, μ] n) μ :=
    integrable_squareVariation (μ := μ) (ℱ := ℱ) hZ hZsq n
  have hMomentEq :
      μ[⟨Z⟩[ℱ, μ] n] = μ[fun ω ↦ (Z n ω) ^ 2] := by
    let M : ℕ → Ω → ℝ := fun k ω ↦ (Z k ω) ^ 2 - ⟨Z⟩[ℱ, μ] k ω
    have hM : Martingale M ℱ μ := by
      simpa [M] using
      square_sub_squareVariation_martingale (μ := μ) (ℱ := ℱ) hZ hZsq
    have hZero :
        (∫ ω, M n ω ∂μ) = 0 := by
      calc
        ∫ ω, M n ω ∂μ = ∫ ω, M 0 ω ∂μ := by
              simpa [M] using (martingale_expectation_eq hM (Nat.zero_le n)).symm
        _ = 0 := by
              have hZzero : Z 0 = 0 := by
                have hmin : (fun ω ↦ min ((0 : ℕ) : ℕ∞) (τK ω)) =
                    fun _ ↦ ((0 : ℕ) : ℕ∞) := funext fun _ ↦ min_eq_left bot_le
                calc
                  Z 0 = stoppedValue Y (fun ω ↦ min ((0 : ℕ) : ℕ∞) (τK ω)) := rfl
                  _ = stoppedValue Y (fun _ ↦ ((0 : ℕ) : ℕ∞)) :=
                    congrArg (stoppedValue Y) hmin
                  _ = 0 := centeredProcess_zero X
              simp [M, hZzero]
    have hSub :
        (∫ ω, M n ω ∂μ) = μ[fun ω ↦ (Z n ω) ^ 2] - μ[⟨Z⟩[ℱ, μ] n] := by
      exact integral_sub (hZsq n) hBracketInt
    rw [hSub] at hZero
    linarith
  have hMomentLe :
      μ[fun ω ↦ (Z n ω) ^ 2] ≤ ((K : ℝ) + R) ^ 2 := by
    have hSqLe :
        ∀ᵐ ω ∂μ, (Z n ω) ^ 2 ≤ ((K : ℝ) + R) ^ 2 := by
      filter_upwards
        [stoppedCentered_abs_le_of_centeredAbsHit (μ := μ) (ℱ := ℱ) hbdd K n] with ω hω
      rcases abs_le.1 hω with ⟨hneg, hpos⟩
      nlinarith
    calc
      μ[fun ω ↦ (Z n ω) ^ 2] ≤ μ[fun _ : Ω ↦ ((K : ℝ) + R) ^ 2] := by
        exact integral_mono_ae (hZsq n) (integrable_const (((K : ℝ) + R) ^ 2)) hSqLe
      _ = ((K : ℝ) + R) ^ 2 := by
        simp
  calc
    μ[stoppedProcess (⟨centeredProcess X⟩[ℱ, μ]) (centeredAbsHitTime X K) n] =
        μ[⟨Z⟩[ℱ, μ] n] := by
          exact integral_congr_ae hBracketEq.symm
    _ = μ[fun ω ↦ (Z n ω) ^ 2] := hMomentEq
    _ ≤ ((K : ℝ) + R) ^ 2 := hMomentLe

/-- For a real martingale on a probability space with almost surely uniformly
bounded increments, the centered square variation stopped when the centered path first reaches
absolute value `K` is almost surely bounded above. -/
private lemma boundedStoppedCenteredSquareVariation_ae [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R)
    (K : ℕ) :
    ∀ᵐ ω ∂μ,
      BddAbove (Set.range fun n ↦
        stoppedProcess (⟨centeredProcess X⟩[ℱ, μ]) (centeredAbsHitTime X K) n ω) := by
  let Y : ℕ → Ω → ℝ := centeredProcess X
  let τK : Ω → ℕ∞ := centeredAbsHitTime X K
  let Z : ℕ → Ω → ℝ := stoppedProcess Y τK
  let A : ℕ → Ω → ℝ := fun n ω ↦ stoppedProcess (⟨Y⟩[ℱ, μ]) τK n ω
  have hY : Martingale Y ℱ μ := Martingale.centered (μ := μ) (ℱ := ℱ) hX
  have hYsq : ∀ k, Integrable (fun ω ↦ (Y k ω) ^ 2) μ := by
    intro k
    exact (memLp_two_iff_integrable_sq
      (((hY.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)).1
      (Martingale.memLp_two_centered_of_bdd_difference (μ := μ) (ℱ := ℱ) hX hbdd k)
  have hτK :
      IsStoppingTime ℱ τK := by
    have hAbsStronglyAdapted : StronglyAdapted ℱ (fun k ω ↦ |Y k ω|) := by
      intro k
      simpa [Real.norm_eq_abs] using (hY.stronglyAdapted k).norm
    simpa [τK, Y, centeredAbsHitTime, Real.norm_eq_abs] using
      (hAbsStronglyAdapted.isStoppingTime_leastGE (K : ℝ))
  have hZ : Martingale Z ℱ μ := by
    rw [martingale_iff]
    refine ⟨?_, hY.submartingale.stoppedProcess hτK⟩
    have hStoppedNegSub : Submartingale (stoppedProcess (-Y) τK) ℱ μ :=
      hY.neg.submartingale.stoppedProcess hτK
    have hStoppedNegEq : stoppedProcess (-Y) τK = -Z := by
      funext k ω
      simp [Z, Y, stoppedProcess]
    simpa [hStoppedNegEq] using hStoppedNegSub.neg
  have hZmemLp : ∀ k, MemLp (Z k) 2 μ := by
    intro k
    refine MemLp.of_bound (((hZ.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)
      ((K : ℝ) + R) ?_
    simpa [Z, Real.norm_eq_abs] using
      stoppedCentered_abs_le_of_centeredAbsHit (μ := μ) (ℱ := ℱ) hbdd K k
  have hZsq : ∀ k, Integrable (fun ω ↦ (Z k ω) ^ 2) μ := by
    intro k
    exact (memLp_two_iff_integrable_sq
      (((hZ.stronglyMeasurable k).mono (ℱ.le k)).aestronglyMeasurable)).1 (hZmemLp k)
  have hBracketEq :
      ∀ n, ⟨Z⟩[ℱ, μ] n =ᵐ[μ] A n := by
    intro n
    simpa [A, Z, Y] using squareVariation_stoppedProcess_ae_eq (μ := μ) (ℱ := ℱ) hYsq τK hτK n
  have hAInt : ∀ n, Integrable (A n) μ := by
    intro n
    exact (integrable_squareVariation (μ := μ) (ℱ := ℱ) hZ hZsq n).congr
      (hBracketEq n)
  have hANonneg : ∀ n, 0 ≤ᵐ[μ] A n := by
    intro n
    filter_upwards [ProbabilityTheory.squareVariation_nonneg_ae hZ hZsq, hBracketEq n] with ω hω hEq
    simpa [hEq] using hω n
  have hAMono : ∀ᵐ ω ∂μ, Monotone fun n ↦ A n ω := by
    filter_upwards [squareVariation_ae_monotone hZ hZsq, ae_all_iff.2 hBracketEq] with ω hMono hEq
    intro n m hnm
    exact (hEq n).symm.trans_le ((hMono hnm).trans_eq (hEq m))
  exact ae_bddAbove_range_of_nonneg_mono_integral_bounded
    (μ := μ) hAInt hANonneg hAMono (((K : ℝ) + R) ^ 2)
    (centeredStoppedSquareVariation_expectation_le (μ := μ) (ℱ := ℱ) hX hbdd K)

/-- For a real martingale on a probability space with almost surely uniformly
bounded increments, the square variation of its centered path is bounded above almost surely
wherever the centered path converges in `ℝ`. -/
private lemma ae_bddAbove_squareVariation_of_centered_existsTendsto [SigmaFiniteFiltration μ ℱ]
    [IsProbabilityMeasure μ] (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R) :
    ∀ᵐ ω ∂μ,
      (∃ c : ℝ, Tendsto (fun n ↦ centeredProcess X n ω) atTop (𝓝 c)) →
        BddAbove (Set.range fun n ↦ ⟨centeredProcess X⟩[ℱ, μ] n ω) := by
  have hStoppedAll :
      ∀ᵐ ω ∂μ, ∀ K : ℕ,
        BddAbove (Set.range fun n ↦
          stoppedProcess (⟨centeredProcess X⟩[ℱ, μ]) (centeredAbsHitTime X K) n ω) := by
    exact ae_all_iff.2 fun K ↦ boundedStoppedCenteredSquareVariation_ae (μ := μ) (ℱ := ℱ) hX hbdd K
  filter_upwards [hStoppedAll] with ω hStoppedAll hconv
  rcases hconv with ⟨c, hc⟩
  rcases hc.bddAbove_range with ⟨u, hu⟩
  rcases hc.bddBelow_range with ⟨l, hl⟩
  let B : ℝ := max u (-l)
  have hBnonneg : 0 ≤ B := by
    have h0u : 0 ≤ u := by
      simpa [centeredProcess_zero] using hu (Set.mem_range_self 0)
    exact h0u.trans (le_max_left _ _)
  have hAbsLe : ∀ n, |centeredProcess X n ω| ≤ B := by
    intro n
    have hUpper : centeredProcess X n ω ≤ u := hu (Set.mem_range_self n)
    have hLower : l ≤ centeredProcess X n ω := hl (Set.mem_range_self n)
    have hUpper' : centeredProcess X n ω ≤ B := by
      exact hUpper.trans (le_max_left _ _)
    have hLower' : -B ≤ centeredProcess X n ω := by
      have hBL : -B ≤ l := by
        dsimp [B]
        linarith [le_max_right u (-l)]
      exact hBL.trans hLower
    exact abs_le.2 ⟨hLower', hUpper'⟩
  let K : ℕ := Nat.ceil B + 1
  have hBK : B < (K : ℝ) := by
    have hceil_le : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hceil' : B < (Nat.ceil B : ℝ) + 1 := by
      linarith
    simpa [K, Nat.cast_add] using hceil'
  have hTop : centeredAbsHitTime X K ω = ⊤ := by
    refine (hittingAfter_eq_top_iff
      (u := fun n ω ↦ |centeredProcess X n ω|)
      (s := Set.Ici (K : ℝ)) (n := 0) (ω := ω)).2 ?_
    intro j _
    have hj : |centeredProcess X j ω| ≤ B := hAbsLe j
    have hj' : |centeredProcess X j ω| < (K : ℝ) := lt_of_le_of_lt hj hBK
    simpa [centeredAbsHitTime, leastGE, Set.mem_Ici, not_le] using hj'
  have hStopped :
      BddAbove (Set.range fun n ↦
        stoppedProcess (⟨centeredProcess X⟩[ℱ, μ]) (centeredAbsHitTime X K) n ω) := hStoppedAll K
  have hRange :
      Set.range (fun n ↦
        stoppedProcess (⟨centeredProcess X⟩[ℱ, μ]) (centeredAbsHitTime X K) n ω) =
        Set.range fun n ↦ ⟨centeredProcess X⟩[ℱ, μ] n ω := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simpa [hTop] using
        (stoppedProcess_eq_of_le (u := ⟨centeredProcess X⟩[ℱ, μ])
          (τ := centeredAbsHitTime X K) (ω := ω) (i := n) (by
            rw [hTop]
            exact le_top)).symm
    · rintro ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      simpa [hTop] using
        (stoppedProcess_eq_of_le (u := ⟨centeredProcess X⟩[ℱ, μ])
          (τ := centeredAbsHitTime X K) (ω := ω) (i := n) (by
            rw [hTop]
            exact le_top))
  simpa [hRange] using hStopped

/-- For a real discrete-time martingale on a probability space with almost surely
uniformly bounded increments, almost every path satisfies four equivalent conditions: it
converges in `ℝ`, it is bounded above, it is bounded below, and its canonical square variation
is bounded above. -/
public theorem ae_tfae_convergence_of_bdd_difference
    [IsProbabilityMeasure μ]
    (hX : Martingale X ℱ μ)
    {R : ℝ≥0} (hbdd : ∀ᵐ ω ∂μ, ∀ n, |X (n + 1) ω - X n ω| ≤ R) :
    ∀ᵐ ω ∂μ,
      List.TFAE [
        ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c),
        BddAbove (Set.range fun n ↦ X n ω),
        BddBelow (Set.range fun n ↦ X n ω),
        BddAbove (Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω)
      ] := by
  classical
  have h12 :
      ∀ᵐ ω ∂μ,
        BddAbove (Set.range fun n ↦ X n ω) ↔
          ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) :=
    hX.submartingale.bddAbove_iff_exists_tendsto (R := R) hbdd
  have h23 :
      ∀ᵐ ω ∂μ,
        BddAbove (Set.range fun n ↦ X n ω) ↔
          BddBelow (Set.range fun n ↦ X n ω) :=
    hX.bddAbove_range_iff_bddBelow_range (R := R) hbdd
  have h14Centered :
      ∀ᵐ ω ∂μ,
        (∃ c : ℝ, Tendsto (fun n ↦ centeredProcess X n ω) atTop (𝓝 c)) →
          BddAbove (Set.range fun n ↦ ⟨centeredProcess X⟩[ℱ, μ] n ω) :=
    ae_bddAbove_squareVariation_of_centered_existsTendsto (μ := μ) (ℱ := ℱ) hX hbdd
  have h14 :
      ∀ᵐ ω ∂μ,
        (∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) →
          BddAbove (Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω) := by
    filter_upwards
      [h14Centered, bddAbove_squareVariation_centered_ae_iff (μ := μ) (ℱ := ℱ) hX hbdd] with ω
        hCentered hSquare hConv
    -- convert the convergence event to the centered process, apply the centered
    -- converse, and transport bounded square variation back to `X`.
    exact hSquare.mp (hCentered ((centeredProcess_exists_tendsto_iff X ω).2 hConv))
  have h41Centered :
      ∀ᵐ ω ∂μ,
        BddAbove (Set.range fun n ↦ ⟨centeredProcess X⟩[ℱ, μ] n ω) →
          ∃ c : ℝ, Tendsto (fun n ↦ centeredProcess X n ω) atTop (𝓝 c) :=
    ae_exists_tendsto_of_bddAbove_centeredSquareVariation (μ := μ) (ℱ := ℱ) hX hbdd
  have h41 :
      ∀ᵐ ω ∂μ,
        BddAbove (Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω) →
          ∃ c : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 c) := by
    filter_upwards
      [h41Centered, bddAbove_squareVariation_centered_ae_iff (μ := μ) (ℱ := ℱ) hX hbdd] with ω
        hCentered hSquare hBdd
    -- transport the square-variation bound to the centered process, use the
    -- centered localization lemma, then add back the initial value.
    exact (centeredProcess_exists_tendsto_iff X ω).1 (hCentered (hSquare.mpr hBdd))
  filter_upwards [h12, h23, h14, h41] with ω h12ω h23ω h14ω h41ω
  tfae_have 1 ↔ 2 := by
    simpa using h12ω.symm
  tfae_have 2 ↔ 3 := by
    exact h23ω
  tfae_have 1 → 4 := by
    intro hConv
    exact h14ω hConv
  tfae_have 4 → 1 := by
    -- the converse direction is proved on the centered martingale by stopping
    -- at square-variation thresholds, then transported back to the original process.
    intro hSquare
    exact h41ω hSquare
  tfae_finish

end MeasureTheory.Martingale
