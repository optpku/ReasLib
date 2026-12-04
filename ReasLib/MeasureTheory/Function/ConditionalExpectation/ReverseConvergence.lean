/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.MeasureTheory.Function.ConditionalExpectation.ReverseL2
public import ReasLib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator

/-!
# Convergence along decreasing σ-algebras

For an integrable real function, conditional expectations along a decreasing
sequence of sub-σ-algebras converge in `L¹` and almost everywhere to the
conditional expectation onto their intersection, provided the measure
restricted to that σ-algebra is σ-finite. On a finite measure space, truncation
reduces the norm convergence to the `L²` case. Finite blocks in reverse order
form martingales, and maximal estimates on those blocks give almost-everywhere
convergence. Finite-measure sets in the intersection extend the results to the
σ-finite case.
-/

public section

namespace MeasureTheory

open Filter ProbabilityTheory
open scoped ProbabilityTheory Topology

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
section FiniteMeasure

variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- A square-integrable reverse conditional-expectation sequence
already converges in `L¹` to the canonical tail conditional expectation. -/
private lemma tendsto_eLpNorm_one_condExp_iInf_of_antitone_memLpTwo {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg2 : MemLp g 2 μ) :
    Tendsto
      (fun n ↦ eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ)
      atTop (𝓝 0) := by
  let C : ENNReal := μ Set.univ ^ ((1 : ℝ) / 2)
  have hiInf_le : (⨅ n : ℕ, m n) ≤ mΩ := by
    exact (iInf_le (fun n : ℕ ↦ m n) 0).trans (hm_le 0)
  have hbound :
      ∀ n,
        eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ ≤
          eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 2 μ * C := by
    intro n
    -- On a finite measure space the exponent comparison bounds the L¹ norm by the L² norm.
    calc
      eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ ≤
          eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 2 μ *
            μ Set.univ ^ (1 - (2 : ℝ)⁻¹) := by
              simpa using
                eLpNorm_le_eLpNorm_mul_rpow_measure_univ
                  (μ := μ) (p := (1 : ENNReal)) (q := (2 : ENNReal))
                  (f := μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) one_le_two
                  (((stronglyMeasurable_condExp.mono (hm_le n)).aestronglyMeasurable).sub
                    ((stronglyMeasurable_condExp.mono hiInf_le).aestronglyMeasurable))
      _ = eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 2 μ * C := by
            congr 1
            have hexp : (1 - (2 : ℝ)⁻¹) = (1 : ℝ) / 2 := by norm_num
            simp [C, hexp]
  have hupper :
      Tendsto
        (fun n ↦ eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 2 μ * C)
        atTop (𝓝 0) := by
    have hC_top : C ≠ ⊤ := by
      exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ)
    simpa [zero_mul] using
      (ENNReal.Tendsto.mul_const
        (tendsto_eLpNorm_two_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hg2))
        (Or.inr hC_top)
  exact
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ zero_le) hbound

omit [IsFiniteMeasure μ] in
/-- Truncating an integrable function at the natural levels converges
to the original function in `L¹`. -/
private lemma tendsto_eLpNorm_one_truncation_sub {g : Ω → ℝ} (hg : Integrable g μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (truncation g (n : ℝ) - g) 1 μ) atTop (𝓝 0) := by
  have hMeas :
      ∀ n : ℕ, AEStronglyMeasurable (truncation g (n : ℝ)) μ := by
    intro n
    exact hg.aestronglyMeasurable.truncation
  have hBound :
      ∀ n : ℕ, ∀ᵐ ω ∂μ, ‖truncation g (n : ℝ) ω‖ ≤ |g ω| := by
    intro n
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using abs_truncation_le_abs_self g (n : ℝ) ω
  have hLim :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ truncation g (n : ℝ) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [] with ω
    have hEventually :
        ∀ᶠ n : ℕ in atTop, truncation g (n : ℝ) ω = g ω := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |g ω|] with n hn
      exact truncation_eq_self hn
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hEventually] with n hn
    exact hn.symm
  have hLintegral :
      Tendsto
        (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal ‖truncation g (n : ℝ) ω - g ω‖ ∂μ)
        atTop (𝓝 0) :=
    tendsto_lintegral_norm_of_dominated_convergence hMeas hg.norm.hasFiniteIntegral hBound hLim
  have hEq :
      (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal ‖truncation g (n : ℝ) ω - g ω‖ ∂μ) =
        fun n : ℕ ↦ ∫⁻ ω, (↑‖truncation g (n : ℝ) ω - g ω‖₊ : ENNReal) ∂μ := by
    funext n
    refine lintegral_congr_ae ?_
    filter_upwards [] with ω
    rw [ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
    rfl
  have hLintegral' :
      Tendsto
        (fun n : ℕ ↦ ∫⁻ ω, (↑‖truncation g (n : ℝ) ω - g ω‖₊ : ENNReal) ∂μ)
        atTop (𝓝 0) := by
    exact hEq ▸ hLintegral
  simpa [eLpNorm_one_eq_lintegral_enorm, enorm_eq_nnnorm] using hLintegral'

/-- Every bounded truncation of an integrable function is in `L²`. -/
private lemma truncation_memLpTwo {g : Ω → ℝ} (hg : Integrable g μ) (n : ℕ) :
    MemLp (truncation g (n : ℝ)) 2 μ := by
  -- Proof comment: on a finite measure space, truncation is uniformly bounded by the cutoff level,
  -- so the generic bounded-function `MemLp` criterion applies directly.
  simpa using
    (hg.aestronglyMeasurable.memLp_truncation (μ := μ) (A := (n : ℝ)) (p := (2 : ENNReal)))

/-- For integrable input on a finite measure space, reverse Lévy convergence in `L¹` holds
along a decreasing sequence of sub-`σ`-algebras, with limit the conditional expectation onto
their infimum. -/
lemma tendsto_eLpNorm_condExp_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    Tendsto
      (fun n ↦ eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ)
      atTop (𝓝 0) := by
  -- Proof comment: fix one truncation level, split the target difference into two truncation
  -- errors and one square-integrable middle term, then send the truncation level to infinity.
  have htrunc :
      Tendsto (fun N : ℕ ↦ eLpNorm (g - truncation g (N : ℝ)) 1 μ) atTop (𝓝 0) := by
    -- Proof comment: the previously proved truncation limit already has the right content after
    -- swapping the subtraction order inside the `L¹` norm.
    simpa [eLpNorm_sub_comm] using tendsto_eLpNorm_one_truncation_sub (μ := μ) (g := g) hg
  rw [ENNReal.tendsto_nhds_zero] at htrunc ⊢
  intro ε hε
  by_cases hε_top : ε = ⊤
  · -- Proof comment: the infinite radius neighborhood is automatic.
    simp [hε_top]
  · rcases WithTop.ne_top_iff_exists.mp hε_top with ⟨εr, rfl⟩
    have hεr_pos : (0 : ENNReal) < (εr : ENNReal) := by
      simpa [gt_iff_lt] using hε
    have hquarter :
        ∀ᶠ N : ℕ in atTop, eLpNorm (g - truncation g (N : ℝ)) 1 μ ≤ (εr : ENNReal) / 4 :=
      htrunc ((εr : ENNReal) / 4) (by
        have hquarterPos : (0 : ENNReal) < (εr : ENNReal) / 4 := by
          rw [ENNReal.div_pos_iff]
          exact ⟨hεr_pos.ne', by norm_num⟩
        simpa using hquarterPos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hquarter
    have hmid :
        Tendsto
          (fun n ↦
            eLpNorm
              (μ[truncation g (N : ℝ) | m n] - μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n])
              1 μ)
          atTop (𝓝 0) :=
      tendsto_eLpNorm_one_condExp_iInf_of_antitone_memLpTwo
        (μ := μ) (m := m) hm_le hm_anti (truncation_memLpTwo (μ := μ) hg N)
    rw [ENNReal.tendsto_nhds_zero] at hmid
    have hhalf :
        ∀ᶠ n : ℕ in atTop,
          eLpNorm
              (μ[truncation g (N : ℝ) | m n] - μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n])
              1 μ ≤
            (εr : ENNReal) / 2 :=
      hmid ((εr : ENNReal) / 2) (by
        have hhalfPos : (0 : ENNReal) < (εr : ENNReal) / 2 := by
          rw [ENNReal.div_pos_iff]
          exact ⟨hεr_pos.ne', by norm_num⟩
        simpa using hhalfPos)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hhalf
    refine Filter.eventually_atTop.2 ⟨M, ?_⟩
    intro n hn
    have htrunc_int : Integrable (truncation g (N : ℝ)) μ :=
      hg.aestronglyMeasurable.integrable_truncation
    have hiInf_le : (⨅ n : ℕ, m n) ≤ mΩ := by
      exact (iInf_le (fun n : ℕ ↦ m n) 0).trans (hm_le 0)
    have hLeftMeas :
        AEStronglyMeasurable
          (μ[g | m n] - μ[truncation g (N : ℝ) | m n]) μ :=
      ((stronglyMeasurable_condExp.mono (hm_le n)).aestronglyMeasurable).sub
        ((stronglyMeasurable_condExp.mono (hm_le n)).aestronglyMeasurable)
    have hMidMeas :
        AEStronglyMeasurable
          (μ[truncation g (N : ℝ) | m n] -
            μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n]) μ :=
      ((stronglyMeasurable_condExp.mono (hm_le n)).aestronglyMeasurable).sub
        ((stronglyMeasurable_condExp.mono hiInf_le).aestronglyMeasurable)
    have hRightMeas :
        AEStronglyMeasurable
          (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n]) μ :=
      ((stronglyMeasurable_condExp.mono hiInf_le).aestronglyMeasurable).sub
        ((stronglyMeasurable_condExp.mono hiInf_le).aestronglyMeasurable)
    have hLeftBound :
        eLpNorm (μ[g | m n] - μ[truncation g (N : ℝ) | m n]) 1 μ ≤
          eLpNorm (g - truncation g (N : ℝ)) 1 μ := by
      calc
        eLpNorm (μ[g | m n] - μ[truncation g (N : ℝ) | m n]) 1 μ =
            eLpNorm (μ[g - truncation g (N : ℝ) | m n]) 1 μ := by
              exact eLpNorm_congr_ae (condExp_sub hg htrunc_int (m n)).symm
        _ ≤ eLpNorm (g - truncation g (N : ℝ)) 1 μ :=
            eLpNorm_one_condExp_le_eLpNorm (μ := μ) (m := m n)
              (f := g - truncation g (N : ℝ))
    have hRightBound :
        eLpNorm (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ ≤
          eLpNorm (g - truncation g (N : ℝ)) 1 μ := by
      calc
        eLpNorm (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ =
            eLpNorm (μ[truncation g (N : ℝ) - g | ⨅ n : ℕ, m n]) 1 μ := by
              exact eLpNorm_congr_ae (condExp_sub htrunc_int hg (⨅ n : ℕ, m n)).symm
        _ ≤ eLpNorm (truncation g (N : ℝ) - g) 1 μ :=
            eLpNorm_one_condExp_le_eLpNorm (μ := μ) (m := ⨅ n : ℕ, m n)
              (f := truncation g (N : ℝ) - g)
        _ = eLpNorm (g - truncation g (N : ℝ)) 1 μ := by
            rw [eLpNorm_sub_comm]
    have hSplit :
        eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ ≤
          eLpNorm (μ[g | m n] - μ[truncation g (N : ℝ) | m n]) 1 μ +
            (eLpNorm
                (μ[truncation g (N : ℝ) | m n] -
                  μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n])
                1 μ +
              eLpNorm
                (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n])
                1 μ) := by
      calc
        eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ =
            eLpNorm
                ((μ[g | m n] - μ[truncation g (N : ℝ) | m n]) +
                  ((μ[truncation g (N : ℝ) | m n] -
                      μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n]) +
                    (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n])))
                1 μ := by
                  refine eLpNorm_congr_ae ?_
                  filter_upwards [] with ω
                  simp [Pi.sub_apply]
        _ ≤
            eLpNorm (μ[g | m n] - μ[truncation g (N : ℝ) | m n]) 1 μ +
              eLpNorm
                ((μ[truncation g (N : ℝ) | m n] -
                    μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n]) +
                  (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n]))
                1 μ := by
                  exact eLpNorm_add_le hLeftMeas (hMidMeas.add hRightMeas) le_rfl
        _ ≤
            eLpNorm (μ[g | m n] - μ[truncation g (N : ℝ) | m n]) 1 μ +
              (eLpNorm
                  (μ[truncation g (N : ℝ) | m n] -
                    μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n])
                  1 μ +
                eLpNorm
                  (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n])
                  1 μ) := by
                    gcongr
                    exact eLpNorm_add_le hMidMeas hRightMeas le_rfl
    have hquarterN :
        eLpNorm (g - truncation g (N : ℝ)) 1 μ ≤ (εr : ENNReal) / 4 :=
      hN N le_rfl
    have hhalfn :
        eLpNorm
            (μ[truncation g (N : ℝ) | m n] - μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n])
            1 μ ≤
          (εr : ENNReal) / 2 :=
      hM n hn
    calc
      eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ ≤
          eLpNorm (μ[g | m n] - μ[truncation g (N : ℝ) | m n]) 1 μ +
            (eLpNorm
                (μ[truncation g (N : ℝ) | m n] -
                  μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n])
                1 μ +
              eLpNorm
                (μ[truncation g (N : ℝ) | ⨅ n : ℕ, m n] - μ[g | ⨅ n : ℕ, m n])
                1 μ) := hSplit
      _ ≤ eLpNorm (g - truncation g (N : ℝ)) 1 μ +
            ((εr : ENNReal) / 2 + eLpNorm (g - truncation g (N : ℝ)) 1 μ) := by
              exact add_le_add hLeftBound (add_le_add hhalfn hRightBound)
      _ ≤ (εr : ENNReal) / 4 + ((εr : ENNReal) / 2 + (εr : ENNReal) / 4) := by
            exact add_le_add hquarterN (add_le_add le_rfl hquarterN)
      _ ≤ εr := by
            have hsumε' : (εr : ℝ) / 4 + ((εr : ℝ) / 2 + (εr : ℝ) / 4) = εr := by
              ring
            have hsumε :
                (εr : ENNReal) / 4 + ((εr : ENNReal) / 2 + (εr : ENNReal) / 4) = εr := by
              exact_mod_cast hsumε'
            exact le_of_eq hsumε

/-- The antitone reverse conditional-expectation sequence already
converges in measure to the tail conditional expectation. -/
lemma tendstoInMeasure_condExp_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    TendstoInMeasure μ (fun n ↦ μ[g | m n]) atTop (μ[g | ⨅ n : ℕ, m n]) := by
  -- Proof comment: reuse the already established `L¹` convergence theorem and convert it to
  -- convergence in measure with the standard `eLpNorm → in measure` bridge.
  have hiInf_le : (⨅ n : ℕ, m n) ≤ mΩ := by
    exact (iInf_le (fun n : ℕ ↦ m n) 0).trans (hm_le 0)
  exact
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n ↦ (stronglyMeasurable_condExp.mono (hm_le n)).aestronglyMeasurable)
      ((stronglyMeasurable_condExp.mono hiInf_le).aestronglyMeasurable)
      (tendsto_eLpNorm_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hg)

/-- Convergence in measure of the reverse conditional-expectation
sequence yields an almost-everywhere convergent subsequence to the tail conditional expectation. -/
private lemma exists_seq_tendsto_ae_condExp_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      ∀ᵐ ω ∂μ, Tendsto (fun k ↦ μ[g | m (N k)] ω) atTop (𝓝 (μ[g | ⨅ n : ℕ, m n] ω)) := by
  -- Proof comment: once the whole family converges in measure, the standard subsequence principle
  -- produces a strictly monotone subsequence with almost-everywhere pointwise convergence.
  exact
    MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
      (tendstoInMeasure_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hg)

/-- The canonical almost-surely convergent subsequence can be thinned so
that its `L¹` distance to the tail conditional expectation decays geometrically. -/
private lemma existsGeometricCondExpSubseq {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ μ[g | m (N k)] ω) atTop (𝓝 (μ[g | ⨅ n : ℕ, m n] ω))) ∧
      ∀ k,
        eLpNorm (μ[g | m (N k)] - μ[g | ⨅ n : ℕ, m n]) 1 μ <
          ((((1 : ENNReal) / 8) ^ (k + 2))) := by
  obtain ⟨N₀, hN₀, hN₀ae⟩ :=
    exists_seq_tendsto_ae_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hg
  let a : ℕ → ENNReal := fun k ↦
    eLpNorm (μ[g | m (N₀ k)] - μ[g | ⨅ n : ℕ, m n]) 1 μ
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    -- Proof comment: the full-sequence `L¹` convergence theorem is stable under strict-mono
    -- reindexing, so the canonical a.e.-convergent subsequence still tends to the tail in `L¹`.
    change Tendsto ((fun n ↦ eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ) ∘ N₀)
      atTop (𝓝 0)
    exact
      (tendsto_eLpNorm_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hg).comp
        hN₀.tendsto_atTop
  have hsmall :
      ∀ k : ℕ, Set.Iio ((((1 : ENNReal) / 8) ^ (k + 2))) ∈ 𝓝 (0 : ENNReal) := by
    intro k
    have hbase : (0 : ENNReal) < (1 : ENNReal) / 8 := by norm_num
    have hpos : (0 : ENNReal) < (((1 : ENNReal) / 8) ^ (k + 2)) := by
      exact ENNReal.pow_pos hbase _
    exact Iio_mem_nhds hpos
  obtain ⟨φ, hφ, hφmem⟩ := Filter.Tendsto.subseq_mem hsmall ha_tendsto
  refine ⟨N₀ ∘ φ, hN₀.comp hφ, ?_, ?_⟩
  · -- Proof comment: composing the already convergent subsequence with the thinning map preserves
    -- its almost-sure pointwise limit.
    filter_upwards [hN₀ae] with ω hω
    exact hω.comp hφ.tendsto_atTop
  · -- Proof comment: the subsequence extractor was chosen so that the `k`-th `L¹` error lies in
    -- the `k`-th shrinking neighborhood of zero.
    intro k
    exact hφmem k

/-- Any almost-everywhere pointwise limit of the reverse
conditional-expectation sequence must agree almost everywhere with the canonical tail conditional
expectation. -/
private lemma aeEq_limit_condExp_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ)
    {l : Ω → ℝ}
    (hl : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[g | m n] ω) atTop (𝓝 (l ω))) :
    l =ᵐ[μ] μ[g | ⨅ n : ℕ, m n] := by
  -- Proof comment: convert the assumed almost-everywhere pointwise convergence into convergence in
  -- measure, then use the already proved convergence-in-measure theorem to identify the limit.
  have hInMeasure_l :
      TendstoInMeasure μ (fun n ↦ μ[g | m n]) atTop l :=
    tendstoInMeasure_of_tendsto_ae
      (fun n ↦ (stronglyMeasurable_condExp.mono (hm_le n)).aestronglyMeasurable) hl
  exact
    tendstoInMeasure_ae_unique hInMeasure_l
      (tendstoInMeasure_condExp_iInf_of_antitone (μ := μ) (m := m) hm_le hm_anti hg)

/-- The conditional-expectation differences on a reversed finite block
form a forward martingale. -/
lemma reverseBlockCondExp_martingale {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (N K : ℕ) :
    Martingale
      (fun j ω ↦ μ[g | m (K - min j (K - N))] ω - μ[g | m K] ω)
      (Filtration.reverseBlock (m := m) hm_le hm_anti N K) μ := by
  let Fblk : Filtration ℕ mΩ := Filtration.reverseBlock (m := m) hm_le hm_anti N K
  have hcond : Martingale (fun j ↦ μ[g | Fblk j]) Fblk μ :=
    martingale_condExp g Fblk μ
  have hconstMeas : StronglyMeasurable[Fblk 0] (μ[g | m K]) := by
    -- Proof comment: the reversed block starts at stage `m K`, so the endpoint conditional
    -- expectation is measurable at time zero of the block filtration.
    change StronglyMeasurable[m (K - min 0 (K - N))] (μ[g | m K])
    rw [Nat.zero_min, Nat.sub_zero]
    exact stronglyMeasurable_condExp
  have hconst : Martingale (fun _ ↦ μ[g | m K]) Fblk μ :=
    martingale_const_fun Fblk μ hconstMeas integrable_condExp
  -- Proof comment: subtract the terminal constant stage from the reversed conditional-
  -- expectation martingale to obtain the centered block martingale.
  change Martingale (fun j ↦ μ[g | m (K - min j (K - N))]) Fblk μ at hcond
  change Martingale
    ((fun j ↦ μ[g | m (K - min j (K - N))]) - fun _ ↦ μ[g | m K]) Fblk μ
  exact hcond.sub hconst

/-- On the normalized reversed block, the truncation `min j (K - N)`
is redundant because every `j ∈ range (K - N + 1)` already lies below `K - N`. -/
private lemma reverseBlockIndex_eq_of_mem_range {N K j : ℕ}
    (hj : j ∈ Finset.range (K - N + 1)) :
    K - min j (K - N) = K - j := by
  -- Proof comment: membership in the normalized finite range gives the endpoint inequality
  -- `j ≤ K - N`, so the block index collapses to the direct reversal `K - j`.
  have hj_le : j ≤ K - N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.min_eq_left hj_le]

/-- The index map `j ↦ K - j` sends the normalized block
`range (K - N + 1)` onto the original interval `Icc N K`. -/
private lemma image_range_reverseBlock_eq_Icc {N K : ℕ} (hNK : N ≤ K) :
    (Finset.range (K - N + 1)).image (fun j => K - j) = Finset.Icc N K := by
  -- Proof comment: every reversed index `K - j` stays inside the block, and conversely every
  -- point of `Icc N K` is obtained from the unique preimage `K - n`.
  ext n
  constructor
  · intro hn
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    have hj_le : j ≤ K - N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hN_le : N ≤ K - j := by
      omega
    exact Finset.mem_Icc.mpr ⟨hN_le, Nat.sub_le _ _⟩
  · intro hn
    rcases Finset.mem_Icc.mp hn with ⟨hN, hK⟩
    refine Finset.mem_image.mpr ?_
    refine ⟨K - n, Finset.mem_range.mpr ?_, ?_⟩
    · have hle : K - n ≤ K - N := Nat.sub_le_sub_left hN K
      exact Nat.lt_succ_iff.mpr hle
    · omega

omit [IsFiniteMeasure μ] in
/-- The block oscillation over `Icc N K` is exactly the finite supremum
of the reversed block process indexed by `range (K - N + 1)`. -/
private lemma blockSupAbs_eq_reverseBlockSup {m : ℕ → MeasurableSpace Ω}
    {g : Ω → ℝ} {N K : ℕ} (hNK : N ≤ K) (ω : Ω) :
    let u : ℕ → Ω → ℝ := fun n ↦ μ[g | m n]
    (Finset.Icc N K).sup' (Finset.nonempty_Icc.mpr hNK) (fun n => |u n ω - u K ω|) =
      (Finset.range (K - N + 1)).sup' Finset.nonempty_range_add_one
        (fun j => |u (K - min j (K - N)) ω - u K ω|) := by
  classical
  let u : ℕ → Ω → ℝ := fun n ↦ μ[g | m n]
  have hImage :
      (Finset.range (K - N + 1)).image (fun j => K - j) = Finset.Icc N K :=
    image_range_reverseBlock_eq_Icc hNK
  have hImageNonempty :
      ((Finset.range (K - N + 1)).image (fun j => K - j)).Nonempty :=
    Finset.nonempty_range_add_one.image (fun j => K - j)
  -- Proof comment: first rewrite the interval as the image of the reversed finite range, then
  -- collapse the residual `min` in the block index on that range.
  calc
    (Finset.Icc N K).sup' (Finset.nonempty_Icc.mpr hNK) (fun n => |u n ω - u K ω|) =
        ((Finset.range (K - N + 1)).image (fun j => K - j)).sup' hImageNonempty
          (fun n => |u n ω - u K ω|) := by
          simp [hImage]
    _ = (Finset.range (K - N + 1)).sup' Finset.nonempty_range_add_one
          (fun j => |u (K - j) ω - u K ω|) := by
            have hne : hImageNonempty.of_image = Finset.nonempty_range_add_one :=
              Subsingleton.elim _ _
            rw [Finset.sup'_image
              (s := Finset.range (K - N + 1))
              (f := fun j => K - j)
              (hs := hImageNonempty)
              (g := fun n => |u n ω - u K ω|), hne]
            rfl
    _ = (Finset.range (K - N + 1)).sup' Finset.nonempty_range_add_one
          (fun j => |u (K - min j (K - N)) ω - u K ω|) := by
            refine Finset.sup'_congr (s := Finset.range (K - N + 1))
              (H := Finset.nonempty_range_add_one) rfl ?_
            intro j hj
            simp [reverseBlockIndex_eq_of_mem_range (N := N) (K := K) hj]

/-- The geometric `L¹` errors from the thinned subsequence are small
enough to dominate the reverse-block bad-event measures by a summable geometric sequence. -/
private lemma geometricBlockTail_le_square_half (k : ℕ) :
    ((1 / 8 : ℝ) ^ (k + 2) + (1 / 8 : ℝ) ^ (k + 3)) ≤
      (((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k)) := by
  have hpow : (1 / 8 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ k := by
    exact pow_le_pow_left₀ (by positivity) (by norm_num) k
  have hquarter :
      (((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k)) = (1 / 4 : ℝ) ^ k := by
    rw [← pow_add]
    have hk : k + k = 2 * k := by
      omega
    rw [hk, pow_mul]
    norm_num
  calc
    ((1 / 8 : ℝ) ^ (k + 2) + (1 / 8 : ℝ) ^ (k + 3)) ≤ 2 * ((1 / 8 : ℝ) ^ (k + 2)) := by
      have hpow_succ : (1 / 8 : ℝ) ^ (k + 3) ≤ (1 / 8 : ℝ) ^ (k + 2) := by
        rw [pow_succ']
        nlinarith [show 0 ≤ (1 / 8 : ℝ) ^ (k + 2) by positivity]
      nlinarith [show 0 ≤ (1 / 8 : ℝ) ^ (k + 2) by positivity, hpow_succ]
    _ = (1 / 32 : ℝ) * (1 / 8 : ℝ) ^ k := by
      rw [pow_add, pow_two]
      ring
    _ ≤ (1 / 4 : ℝ) ^ k := by
      nlinarith [show 0 ≤ (1 / 8 : ℝ) ^ k by positivity,
        show 0 ≤ (1 / 4 : ℝ) ^ k by positivity, hpow]
    _ = (((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k)) := hquarter.symm

/-- Doob's `L¹` tail bound controls the oscillation event on one reverse
block by the `L¹` norm of the endpoint difference. -/
lemma reverseBlockSup_event_le_eLpNormOne {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ}
    {N K : ℕ} (hNK : N ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ENNReal.ofReal ε *
        μ {ω |
          ε ≤ (Finset.Icc N K).sup' (Finset.nonempty_Icc.mpr hNK)
            (fun n => |μ[g | m n] ω - μ[g | m K] ω|)} ≤
      eLpNorm (μ[g | m N] - μ[g | m K]) 1 μ := by
  let Fblk : Filtration ℕ mΩ := Filtration.reverseBlock (m := m) hm_le hm_anti N K
  let Y : ℕ → Ω → ℝ :=
    fun j ω ↦ μ[g | m (K - min j (K - N))] ω - μ[g | m K] ω
  have hY : Martingale Y Fblk μ := by
    simpa [Fblk, Y] using reverseBlockCondExp_martingale (μ := μ) (m := m) hm_le hm_anti
      (g := g) N K
  have hAbs : Submartingale (fun j ω ↦ |Y j ω|) Fblk μ := by
    have habs : (fun j ω ↦ |Y j ω|) = Y ⊔ -Y := by
      funext j ω
      change |Y j ω| = max (Y j ω) (-Y j ω)
      exact abs_eq_max_neg
    rw [habs]
    exact hY.submartingale.sup hY.neg.submartingale
  have hdoob := MeasureTheory.maximal_ineq hAbs (fun j ω ↦ abs_nonneg (Y j ω))
    (ε := ⟨ε, hε.le⟩) (K - N)
  rw [ofReal_integral_eq_lintegral_ofReal (hAbs.integrable (K - N)).restrict
    (Eventually.of_forall fun ω ↦ abs_nonneg (Y (K - N) ω))] at hdoob
  have hbound := hdoob.trans (setLIntegral_le_lintegral _ _)
  change ENNReal.ofNNReal (NNReal.mk ε hε.le) *
      μ {ω | ε ≤ (Finset.range (K - N + 1)).sup' Finset.nonempty_range_add_one
        (fun j ↦ |Y j ω|)} ≤ ∫⁻ ω, ENNReal.ofReal |Y (K - N) ω| ∂μ at hbound
  have hnorm :
      (∫⁻ ω, ENNReal.ofReal |μ[g | m N] ω - μ[g | m K] ω| ∂μ) =
        eLpNorm (μ[g | m N] - μ[g | m K]) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lintegral_congr_ae ?_
    filter_upwards [] with ω
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (ofReal_norm (μ[g | m N] ω - μ[g | m K] ω))
  -- Proof comment: rewrite Doob's running maximum event back to the original block oscillation and
  -- identify the terminal sample with the endpoint difference.
  calc
    ENNReal.ofReal ε *
        μ {ω |
          ε ≤ (Finset.Icc N K).sup' (Finset.nonempty_Icc.mpr hNK)
            (fun n => |μ[g | m n] ω - μ[g | m K] ω|)} ≤
      ∫⁻ ω, ENNReal.ofReal |μ[g | m N] ω - μ[g | m K] ω| ∂μ := by
        simpa [Y, ENNReal.ofReal_eq_coe_nnreal hε.le,
          blockSupAbs_eq_reverseBlockSup (m := m) (g := g) hNK,
          Nat.sub_sub_self hNK] using hbound
    _ = eLpNorm (μ[g | m N] - μ[g | m K]) 1 μ := hnorm

/-- After thinning to the geometric subsequence, the reverse-block bad
events have a finite total mass. -/
private lemma summableReverseBlockBadEvents {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ N : ℕ → ℕ, ∃ hN : StrictMono N,
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ μ[g | m (N k)] ω) atTop (𝓝 (μ[g | ⨅ n : ℕ, m n] ω))) ∧
      ((∑' k : ℕ,
          μ {ω |
            (((1 : ℝ) / 2) ^ k) ≤
              (Finset.Icc (N k) (N (k + 1))).sup'
                (Finset.nonempty_Icc.mpr (Nat.le_of_lt (hN (Nat.lt_succ_self k))))
                (fun n => |μ[g | m n] ω - μ[g | m (N (k + 1))] ω|)}) < (⊤ : ENNReal)) := by
  obtain ⟨N, hN, hNae, hgeom⟩ :=
    existsGeometricCondExpSubseq (μ := μ) (m := m) hm_le hm_anti hg
  let A : ℕ → Set Ω := fun k ↦
    {ω |
      (((1 : ℝ) / 2) ^ k) ≤
        (Finset.Icc (N k) (N (k + 1))).sup'
          (Finset.nonempty_Icc.mpr (Nat.le_of_lt (hN (Nat.lt_succ_self k))))
          (fun n => |μ[g | m n] ω - μ[g | m (N (k + 1))] ω|)}
  have hiInf_le : (⨅ n : ℕ, m n) ≤ mΩ := by
    exact (iInf_le (fun n : ℕ ↦ m n) 0).trans (hm_le 0)
  have hOneEighth : ((1 : ENNReal) / 8) = ENNReal.ofReal (1 / 8 : ℝ) := by
    rw [show (1 : ENNReal) = ENNReal.ofReal (1 : ℝ) by norm_num]
    rw [show (8 : ENNReal) = ENNReal.ofReal (8 : ℝ) by norm_num]
    rw [← ENNReal.ofReal_div_of_pos (show (0 : ℝ) < 8 by norm_num)]
  have hA : ∀ k : ℕ, μ (A k) ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := by
    intro k
    have hNk : N k ≤ N (k + 1) := Nat.le_of_lt (hN (Nat.lt_succ_self k))
    have hleftMeas :
        AEStronglyMeasurable (μ[g | m (N k)] - μ[g | ⨅ n : ℕ, m n]) μ :=
      ((stronglyMeasurable_condExp.mono (hm_le (N k))).aestronglyMeasurable).sub
        ((stronglyMeasurable_condExp.mono hiInf_le).aestronglyMeasurable)
    have hrightMeas :
        AEStronglyMeasurable (μ[g | ⨅ n : ℕ, m n] - μ[g | m (N (k + 1))]) μ :=
      ((stronglyMeasurable_condExp.mono hiInf_le).aestronglyMeasurable).sub
        ((stronglyMeasurable_condExp.mono (hm_le (N (k + 1)))).aestronglyMeasurable)
    have hsplit :
        eLpNorm (μ[g | m (N k)] - μ[g | m (N (k + 1))]) 1 μ ≤
          eLpNorm (μ[g | m (N k)] - μ[g | ⨅ n : ℕ, m n]) 1 μ +
            eLpNorm (μ[g | ⨅ n : ℕ, m n] - μ[g | m (N (k + 1))]) 1 μ := by
      calc
        eLpNorm (μ[g | m (N k)] - μ[g | m (N (k + 1))]) 1 μ =
            eLpNorm
              ((μ[g | m (N k)] - μ[g | ⨅ n : ℕ, m n]) +
                (μ[g | ⨅ n : ℕ, m n] - μ[g | m (N (k + 1))])) 1 μ := by
                  refine eLpNorm_congr_ae ?_
                  filter_upwards [] with ω
                  simp [Pi.sub_apply]
        _ ≤
            eLpNorm (μ[g | m (N k)] - μ[g | ⨅ n : ℕ, m n]) 1 μ +
              eLpNorm (μ[g | ⨅ n : ℕ, m n] - μ[g | m (N (k + 1))]) 1 μ := by
                exact eLpNorm_add_le hleftMeas hrightMeas le_rfl
    have hgeomBound :
        eLpNorm (μ[g | m (N k)] - μ[g | m (N (k + 1))]) 1 μ ≤
          ENNReal.ofReal ((((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k))) := by
      calc
        eLpNorm (μ[g | m (N k)] - μ[g | m (N (k + 1))]) 1 μ ≤
            eLpNorm (μ[g | m (N k)] - μ[g | ⨅ n : ℕ, m n]) 1 μ +
              eLpNorm (μ[g | ⨅ n : ℕ, m n] - μ[g | m (N (k + 1))]) 1 μ := hsplit
        _ ≤
            ((1 : ENNReal) / 8) ^ (k + 2) + ((1 : ENNReal) / 8) ^ (k + 3) := by
              exact add_le_add (hgeom k).le (by simpa [eLpNorm_sub_comm] using (hgeom (k + 1)).le)
        _ = ENNReal.ofReal (((1 / 8 : ℝ) ^ (k + 2)) + ((1 / 8 : ℝ) ^ (k + 3))) := by
          have hpow1 : ((1 : ENNReal) / 8) ^ (k + 2) = ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 2)) := by
            rw [hOneEighth, ENNReal.ofReal_pow (by positivity)]
          have hpow2 : ((1 : ENNReal) / 8) ^ (k + 3) = ENNReal.ofReal ((1 / 8 : ℝ) ^ (k + 3)) := by
            rw [hOneEighth, ENNReal.ofReal_pow (by positivity)]
          rw [hpow1, hpow2, ← ENNReal.ofReal_add]
          · positivity
          · positivity
        _ ≤ ENNReal.ofReal ((((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k))) := by
          exact ENNReal.ofReal_le_ofReal (geometricBlockTail_le_square_half k)
    have hdoob :
        ENNReal.ofReal (((1 : ℝ) / 2) ^ k) * μ (A k) ≤
          eLpNorm (μ[g | m (N k)] - μ[g | m (N (k + 1))]) 1 μ := by
      simpa [A] using
        reverseBlockSup_event_le_eLpNormOne (μ := μ) (m := m) hm_le hm_anti (g := g)
          (N := N k) (K := N (k + 1)) hNk (ε := ((1 : ℝ) / 2) ^ k) (by positivity)
    have hk0 : ENNReal.ofReal (((1 : ℝ) / 2) ^ k) ≠ 0 := by
      positivity
    have hmul :
        ENNReal.ofReal (((1 : ℝ) / 2) ^ k) * μ (A k) ≤
          ENNReal.ofReal (((1 : ℝ) / 2) ^ k) * ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := by
      exact hdoob.trans (by
        simpa [ENNReal.ofReal_mul] using hgeomBound)
    have hmul' :
        μ (A k) * ENNReal.ofReal (((1 : ℝ) / 2) ^ k) ≤
          ENNReal.ofReal (((1 : ℝ) / 2) ^ k) * ENNReal.ofReal (((1 : ℝ) / 2) ^ k) := by
      simpa [mul_comm] using hmul
    exact (ENNReal.mul_le_mul_iff_left hk0 ENNReal.ofReal_ne_top).1 hmul'
  have hgeomSummable : Summable (fun k : ℕ ↦ (((1 : ℝ) / 2) : ℝ) ^ k) :=
    summable_geometric_two
  have hgeom_ne_top :
      (∑' k : ℕ, ENNReal.ofReal ((((1 : ℝ) / 2) : ℝ) ^ k)) ≠ ⊤ := by
    simpa using hgeomSummable.tsum_ofReal_ne_top
  have hsum_lt_top : (∑' k : ℕ, μ (A k)) < (⊤ : ENNReal) := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hA) ?_
    exact lt_top_iff_ne_top.mpr hgeom_ne_top
  exact ⟨N, hN, hNae, hsum_lt_top⟩

/-- On the geometric subsequence, almost every sample path has
eventually small oscillation on each adjacent reverse block. -/
private lemma ae_eventually_small_reverseBlocks {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∃ N : ℕ → ℕ, ∃ _ : StrictMono N,
      (∀ᵐ ω ∂μ, Tendsto (fun k ↦ μ[g | m (N k)] ω) atTop (𝓝 (μ[g | ⨅ n : ℕ, m n] ω))) ∧
      ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
        ∀ n ∈ Finset.Icc (N k) (N (k + 1)),
          |μ[g | m n] ω - μ[g | m (N (k + 1))] ω| < (((1 : ℝ) / 2) ^ k) := by
  obtain ⟨N, hN, hNae, hsum⟩ :=
    summableReverseBlockBadEvents (μ := μ) (m := m) hm_le hm_anti hg
  let A : ℕ → Set Ω := fun k ↦
    {ω |
      (((1 : ℝ) / 2) ^ k) ≤
        (Finset.Icc (N k) (N (k + 1))).sup'
          (Finset.nonempty_Icc.mpr (Nat.le_of_lt (hN (Nat.lt_succ_self k))))
          (fun n => |μ[g | m n] ω - μ[g | m (N (k + 1))] ω|)}
  refine ⟨N, hN, hNae, ?_⟩
  filter_upwards [MeasureTheory.ae_eventually_notMem (μ := μ) (s := A) hsum.ne] with ω hω
  refine hω.mono ?_
  intro k hk n hn
  have hsup_lt :
      (Finset.Icc (N k) (N (k + 1))).sup'
          (Finset.nonempty_Icc.mpr (Nat.le_of_lt (hN (Nat.lt_succ_self k))))
          (fun n => |μ[g | m n] ω - μ[g | m (N (k + 1))] ω|) < (((1 : ℝ) / 2) ^ k) := by
    exact not_le.mp hk
  exact
    (Finset.le_sup' (s := Finset.Icc (N k) (N (k + 1)))
      (f := fun j => |μ[g | m j] ω - μ[g | m (N (k + 1))] ω|) hn).trans_lt hsup_lt

/-- `Nat.findGreatest` places every large index inside the adjacent
strict-mono block determined by the largest stage below it. -/
private lemma blockIndex_memIcc_of_strictMono {N : ℕ → ℕ} (hN : StrictMono N) {n : ℕ}
    (hn : N 0 ≤ n) :
    let k := Nat.findGreatest (fun j ↦ N j ≤ n) n
    n ∈ Finset.Icc (N k) (N (k + 1)) := by
  let k := Nat.findGreatest (fun j ↦ N j ≤ n) n
  -- Proof comment: the `findGreatest` index is, by definition, the last stage below `n`.
  change n ∈ Finset.Icc (N k) (N (k + 1))
  rw [Finset.mem_Icc]
  constructor
  · simpa [k] using
      Nat.findGreatest_spec (P := fun j ↦ N j ≤ n) (m := 0) (Nat.zero_le n) hn
  · -- Proof comment: if the next stage were still below `n`, the chosen index would not be
    -- maximal.
    by_contra hUpper
    have hkUpper : N (k + 1) ≤ n := le_of_lt (not_le.mp hUpper)
    have hkLe : k + 1 ≤ n := by
      exact le_trans (StrictMono.id_le hN (k + 1)) hkUpper
    have hnot : ¬ N (k + 1) ≤ n := by
      exact
        Nat.findGreatest_is_greatest (P := fun j ↦ N j ≤ n) (k := k + 1) (n := n)
          (by simp [k]) hkLe
    exact hnot hkUpper

/-- A convergent strict-mono subsequence plus vanishing oscillation on
the adjacent blocks forces convergence of the whole real sequence. -/
private lemma tendsto_of_tendsto_subseq_of_eventuallySmallBlocks
    {u : ℕ → ℝ} {c : ℝ} {N : ℕ → ℕ} (hN : StrictMono N)
    (hsub : Tendsto (fun k ↦ u (N k)) atTop (𝓝 c))
    (hblock :
      ∀ᶠ k in atTop, ∀ n ∈ Finset.Icc (N k) (N (k + 1)),
        |u n - u (N (k + 1))| < (((1 : ℝ) / 2) ^ k)) :
    Tendsto u atTop (𝓝 c) := by
  have hsubShift : Tendsto (fun k ↦ u (N (k + 1))) atTop (𝓝 c) := by
    -- Proof comment: shifting the subsequence by one step keeps the same limit.
    change Tendsto ((fun k ↦ u (N k)) ∘ fun k : ℕ ↦ k + 1) atTop (𝓝 c)
    exact hsub.comp (tendsto_add_atTop_nat 1)
  have hgeom : Tendsto (fun k : ℕ ↦ (((1 : ℝ) / 2) ^ k)) atTop (𝓝 0) := by
    -- Proof comment: the geometric block radii shrink to `0`.
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hεhalf : 0 < ε / 2 := by positivity
  have hsubHalf : ∀ᶠ k in atTop, |u (N (k + 1)) - c| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using Metric.tendsto_atTop.1 hsubShift (ε / 2) hεhalf
  have hgeomHalf : ∀ᶠ k in atTop, (((1 : ℝ) / 2) ^ k) < ε / 2 := by
    have habs : ∀ᶠ k in atTop, |(((1 : ℝ) / 2) ^ k)| < ε / 2 := by
      simpa [Real.dist_eq] using Metric.tendsto_atTop.1 hgeom (ε / 2) hεhalf
    filter_upwards [habs] with k hk
    have hnonneg : 0 ≤ (((1 : ℝ) / 2) ^ k) := by positivity
    simpa [abs_of_nonneg hnonneg] using hk
  have hAll :
      ∀ᶠ k in atTop,
        (∀ n ∈ Finset.Icc (N k) (N (k + 1)),
            |u n - u (N (k + 1))| < (((1 : ℝ) / 2) ^ k)) ∧
          |u (N (k + 1)) - c| < ε / 2 ∧ (((1 : ℝ) / 2) ^ k) < ε / 2 := by
    filter_upwards [hblock, hsubHalf, hgeomHalf] with k hkBlock hkSub hkGeom
    exact ⟨hkBlock, hkSub, hkGeom⟩
  rcases eventually_atTop.1 hAll with ⟨K, hK⟩
  refine ⟨N K, ?_⟩
  intro n hn
  let k := Nat.findGreatest (fun j ↦ N j ≤ n) n
  have hn0 : N 0 ≤ n := le_trans (hN.monotone (Nat.zero_le K)) hn
  have hkMem : n ∈ Finset.Icc (N k) (N (k + 1)) := by
    -- Proof comment: every large index belongs to the block indexed by its greatest lower stage.
    simpa [k] using blockIndex_memIcc_of_strictMono (N := N) hN hn0
  have hk_ge : K ≤ k := by
    -- Proof comment: the threshold block index is itself admissible for the `findGreatest`
    -- predicate once `n ≥ N K`.
    refine Nat.le_findGreatest ?_ hn
    exact le_trans (StrictMono.id_le hN K) hn
  have hkData := hK k hk_ge
  have hkBlock : |u n - u (N (k + 1))| < (((1 : ℝ) / 2) ^ k) := hkData.1 n hkMem
  have hkSub : |u (N (k + 1)) - c| < ε / 2 := hkData.2.1
  have hkGeom : (((1 : ℝ) / 2) ^ k) < ε / 2 := hkData.2.2
  have htriangle : |u n - c| ≤ |u n - u (N (k + 1))| + |u (N (k + 1)) - c| := by
    -- Proof comment: compare `u n` to the common limit through the right endpoint of its block.
    simpa [abs_sub_comm] using abs_sub_le (u n) (u (N (k + 1))) c
  have hsum : |u n - u (N (k + 1))| + |u (N (k + 1)) - c| < ε := by
    have hmid :
        |u n - u (N (k + 1))| + |u (N (k + 1)) - c| <
          (((1 : ℝ) / 2) ^ k) + ε / 2 :=
      add_lt_add hkBlock hkSub
    have hsmall : (((1 : ℝ) / 2) ^ k) + ε / 2 < ε := by
      calc
        (((1 : ℝ) / 2) ^ k) + ε / 2 < ε / 2 + ε / 2 := by
          simpa [add_comm] using add_lt_add_right hkGeom (ε / 2)
        _ = ε := by ring
    exact lt_trans hmid hsmall
  -- Proof comment: the triangle bound and the two `ε / 2` estimates close the metric criterion.
  simpa [Real.dist_eq] using lt_of_le_of_lt htriangle hsum

/-- For integrable input on a finite measure space, reverse Lévy convergence holds almost
surely along a decreasing sequence of sub-`σ`-algebras, with limit the conditional expectation
onto their infimum. -/
lemma tendsto_ae_condExp_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[g | m n] ω) atTop (𝓝 (μ[g | ⨅ n : ℕ, m n] ω)) := by
  obtain ⟨N, hN, hNae, hBlockAe⟩ := ae_eventually_small_reverseBlocks hm_le hm_anti hg
  -- On the common full-measure event, small block oscillations extend subsequence convergence.
  filter_upwards [hNae, hBlockAe] with ω hωsub hωblock
  exact tendsto_of_tendsto_subseq_of_eventuallySmallBlocks hN hωsub hωblock

/-- The reverse conditional-expectation sequence admits an almost-
everywhere pointwise limit along the full antitone family. -/
private lemma aeExistsPointwiseLimit_condExp_iInf_of_antitone {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m) {g : Ω → ℝ} (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n ↦ μ[g | m n] ω) atTop (𝓝 c) := by
  filter_upwards [tendsto_ae_condExp_iInf_of_antitone hm_le hm_anti hg] with ω hω
  exact ⟨μ[g | ⨅ n : ℕ, m n] ω, hω⟩

end FiniteMeasure

section SigmaFinite

open Set
open scoped ENNReal

variable {μ : Measure Ω}

/-- A spanning slice of a trimmed measure has finite ambient measure. -/
private lemma finiteSpanningSlice_measure_lt_top
    {mInf : MeasurableSpace Ω} (hmInf : mInf ≤ mΩ)
    (S : (μ.trim hmInf).FiniteSpanningSetsIn {s | MeasurableSet[mInf] s}) (k : ℕ) :
    μ (S.set k) < ∞ := by
  -- Proof comment: each spanning slice is finite for the trimmed measure, and on
  -- `mInf`-measurable sets the trimmed and ambient measures coincide.
  have hs_mInf : MeasurableSet[mInf] (S.set k) := S.set_mem k
  simpa [trim_measurableSet_eq hmInf hs_mInf] using S.finite k

/-- Finite spanning slices of the limiting `σ`-algebra inherit the
restricted reverse-Lévy `L¹` convergence. -/
private theorem finiteSpanningSlice_condExp_tendstoL1
    {g : Ω → ℝ} (hInt : Integrable g μ)
    {mInf : MeasurableSpace Ω} (hmInf : mInf ≤ mΩ)
    {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m)
    (hiInf : (⨅ n : ℕ, m n) = mInf)
    (S : (μ.trim hmInf).FiniteSpanningSetsIn {s | MeasurableSet[mInf] s}) :
    ∀ k : ℕ,
      Tendsto
        (fun n ↦
          eLpNorm
            (((μ.restrict (S.set k))[g | m n]) -
              ((μ.restrict (S.set k))[g | mInf]))
            1 (μ.restrict (S.set k)))
        atTop (𝓝 0) := by
  have hiInf' : mInf = ⨅ n : ℕ, m n := hiInf.symm
  subst mInf
  intro k
  have hs_fin : μ (S.set k) < ∞ :=
    finiteSpanningSlice_measure_lt_top hmInf S k
  exact @tendsto_eLpNorm_condExp_iInf_of_antitone Ω mΩ (μ.restrict (S.set k))
    (isFiniteMeasure_restrict.2 hs_fin.ne) m hm_le hm_anti g hInt.restrict

/-- Finite partial unions of a trimmed finite spanning family are
ambient measurable. -/
private lemma finiteSpanningPartialUnion_measurable
    {mTrim : MeasurableSpace Ω} (hm : mTrim ≤ mΩ)
    (S : (μ.trim hm).FiniteSpanningSetsIn {s | MeasurableSet[mTrim] s}) :
    ∀ N : ℕ, MeasurableSet[mΩ] (⋃ k ∈ Finset.range (N + 1), S.set k) := by
  intro N
  -- Proof comment: every partial union uses only finitely many `mTrim`-measurable sets, and
  -- `hm` transports that measurability to the ambient space.
  exact Finset.measurableSet_biUnion _ fun k _ ↦ hm _ (S.set_mem k)

/-- The complements of the finite partial unions of a finite spanning
family carry asymptotically no `|g|`-mass. -/
private lemma tendsto_setIntegral_abs_compl_finiteSpanning
    {mTrim : MeasurableSpace Ω} (hm : mTrim ≤ mΩ)
    (S : (μ.trim hm).FiniteSpanningSetsIn {s | MeasurableSet[mTrim] s})
    {g : Ω → ℝ} (hg : Integrable g μ) :
    Tendsto
      (fun N : ℕ ↦ ∫ ω in (⋃ k ∈ Finset.range (N + 1), S.set k)ᶜ, |g ω| ∂μ)
      atTop (𝓝 0) := by
  let U : ℕ → Set Ω := fun N ↦ ⋃ k ∈ Finset.range (N + 1), S.set k
  have hU_meas : ∀ N : ℕ, MeasurableSet[mΩ] (U N) := by
    intro N
    exact Finset.measurableSet_biUnion _ fun k _ ↦ hm _ (S.set_mem k)
  have h_meas :
      ∀ N : ℕ, AEStronglyMeasurable[mΩ] ((U N)ᶜ.indicator fun ω ↦ |g ω|) μ := by
    intro N
    exact hg.norm.aestronglyMeasurable.indicator (hU_meas N).compl
  have h_bound :
      ∀ N : ℕ, ∀ᵐ ω ∂μ, ‖((U N)ᶜ.indicator fun ω' ↦ |g ω'|) ω‖ ≤ |g ω| := by
    intro N
    -- Proof comment: the complement indicator either keeps `|g|` or replaces it by `0`.
    exact Filter.Eventually.of_forall fun ω ↦ by
      by_cases hω : ω ∈ (U N)ᶜ <;> simp [hω, abs_nonneg]
  have h_lim :
      ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((U N)ᶜ.indicator fun ω' ↦ |g ω'|) ω) atTop (𝓝 0) := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have hω_cover : ω ∈ ⋃ i : ℕ, S.set i := by
      simpa [S.spanning] using (show ω ∈ (Set.univ : Set Ω) from trivial)
    rcases mem_iUnion.mp hω_cover with ⟨k, hk⟩
    have hmem : ∀ᶠ N : ℕ in atTop, ω ∈ U N := by
      refine (Filter.eventually_ge_atTop k).mono fun N hN ↦ ?_
      refine mem_iUnion.2 ⟨k, ?_⟩
      refine mem_iUnion.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hN), hk⟩
    have hzero :
        (fun N : ℕ ↦ ((U N)ᶜ.indicator fun ω' ↦ |g ω'|) ω) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [hmem] with N hN
      rw [Set.indicator_of_notMem]
      exact fun hωc ↦ hωc hN
    exact Tendsto.congr' hzero.symm tendsto_const_nhds
  have h_indicator :
      Tendsto
        (fun N : ℕ ↦ ∫ ω, ((U N)ᶜ.indicator fun ω' ↦ |g ω'|) ω ∂μ)
        atTop (𝓝 0) := by
    -- Proof comment: dominated convergence now runs on the ambient indicator family without any
    -- restricted-measure transport.
    simpa using
      (MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun ω ↦ |g ω|) h_meas hg.norm h_bound h_lim)
  -- Proof comment: rewrite the ambient indicator integrals back to the desired set integrals.
  have hrewrite :
      (fun N : ℕ ↦ ∫ ω, ((U N)ᶜ.indicator fun ω' ↦ |g ω'|) ω ∂μ) =
        fun N : ℕ ↦ ∫ ω in (U N)ᶜ, |g ω| ∂μ := by
    funext N
    rw [MeasureTheory.integral_indicator (hU_meas N).compl]
  rw [hrewrite] at h_indicator
  simpa [U] using h_indicator

/-- On exponent `1`, the `L¹` seminorm of an indicator is the
corresponding set integral of the absolute value. -/
private lemma eLpNorm_indicator_eq_ofReal_setIntegral_abs
    {s : Set Ω} (hs : MeasurableSet s) {f : Ω → ℝ} (hf : Integrable f μ) :
    eLpNorm (s.indicator f) 1 μ = ENNReal.ofReal (∫ ω in s, |f ω| ∂μ) := by
  -- Proof comment: move the indicator into the restricted measure and then use the `p = 1`
  -- seminorm formula there.
  rw [MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict hs,
    MeasureTheory.eLpNorm_one_eq_lintegral_enorm,
    ← MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm hf.restrict]
  simp [Real.norm_eq_abs]

/-- The `L¹` mass of `g` on the complements of the finite partial
unions tends to zero. -/
private lemma tendsto_eLpNorm_indicator_compl_finiteSpanning
    {mTrim : MeasurableSpace Ω} (hm : mTrim ≤ mΩ)
    (S : (μ.trim hm).FiniteSpanningSetsIn {s | MeasurableSet[mTrim] s})
    {g : Ω → ℝ} (hg : Integrable g μ) :
    Tendsto
      (fun N : ℕ ↦
        eLpNorm (((⋃ k ∈ Finset.range (N + 1), S.set k)ᶜ).indicator g) 1 μ)
      atTop (𝓝 0) := by
  have hRewrite :
      ∀ N : ℕ,
        eLpNorm (((⋃ k ∈ Finset.range (N + 1), S.set k)ᶜ).indicator g) 1 μ =
          ENNReal.ofReal
            (∫ ω in (⋃ k ∈ Finset.range (N + 1), S.set k)ᶜ, |g ω| ∂μ) := by
    intro N
    -- Proof comment: rewrite the `L¹` norm of the complement indicator back to the
    -- corresponding set integral of `|g|`.
    simpa using
      (eLpNorm_indicator_eq_ofReal_setIntegral_abs (mΩ := mΩ) (μ := μ)
        (s := (⋃ k ∈ Finset.range (N + 1), S.set k)ᶜ) (f := g)
        ((finiteSpanningPartialUnion_measurable
          (mΩ := mΩ) (μ := μ) (mTrim := mTrim) hm S N).compl) hg)
  -- Proof comment: the set-integral tail already tends to `0`, and `ENNReal.ofReal` is
  -- continuous at the origin.
  refine Tendsto.congr' (Filter.Eventually.of_forall fun N ↦ (hRewrite N).symm) ?_
  simpa [Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_setIntegral_abs_compl_finiteSpanning
        (mΩ := mΩ) (μ := μ) (mTrim := mTrim) hm S hg)

/-- On each finite spanning slice, the ambient indicator form of the
conditional-expectation difference inherits the restricted reverse-Lévy `L¹` convergence. -/
private lemma finiteSpanningSlice_indicator_condExp_tendstoL1
    {g : Ω → ℝ} (hInt : Integrable g μ)
    {mInf : MeasurableSpace Ω} (hmInf : mInf ≤ mΩ)
    {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m)
    (hiInf : (⨅ n : ℕ, m n) = mInf)
    (S : (μ.trim hmInf).FiniteSpanningSetsIn {s | MeasurableSet[mInf] s}) :
    ∀ k : ℕ,
      Tendsto
        (fun n ↦
          eLpNorm ((S.set k).indicator (μ[g | m n] - μ[g | mInf])) 1 μ)
        atTop (𝓝 0) := by
  intro k
  let s : Set Ω := S.set k
  have hs_mInf : MeasurableSet[mInf] s := S.set_mem k
  have hs : MeasurableSet[mΩ] s := hmInf _ hs_mInf
  change Tendsto (fun n ↦ eLpNorm (s.indicator (μ[g | m n] - μ[g | mInf])) 1 μ) atTop (𝓝 0)
  have hmInf_le : ∀ n, mInf ≤ m n := by
    intro n
    rw [← hiInf]
    exact iInf_le m n
  have hs_m : ∀ n, MeasurableSet[m n] s := by
    intro n
    exact hmInf_le n _ hs_mInf
  have hRewrite :
      ∀ n : ℕ,
        eLpNorm (s.indicator (μ[g | m n] - μ[g | mInf])) 1 μ =
          eLpNorm (((μ.restrict s)[g | m n]) - ((μ.restrict s)[g | mInf])) 1
            (μ.restrict s) := by
    intro n
    -- Proof comment: rewrite the ambient indicator norm to the restricted slice norm and then
    -- transport both conditional expectations across restriction.
    calc
      eLpNorm (s.indicator (μ[g | m n] - μ[g | mInf])) 1 μ
          = eLpNorm (μ[g | m n] - μ[g | mInf]) 1 (μ.restrict s) := by
              simpa using
                (MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict (μ := μ) (p := (1 : ℝ≥0∞))
                  (f := μ[g | m n] - μ[g | mInf]) hs)
      _ = eLpNorm (((μ.restrict s)[g | m n]) - ((μ.restrict s)[g | mInf])) 1 (μ.restrict s) := by
            refine eLpNorm_congr_ae ?_
            exact
              ((@condExp_restrict_ae_eq_restrict Ω ℝ (m n) mΩ _ _ _ μ g s (hm_le n)
                  (@sigmaFiniteTrim_mono Ω (m n) mInf mΩ μ (hm_le n) (hmInf_le n) S.sigmaFinite)
                  (hs_m n) hInt).symm.sub
                (@condExp_restrict_ae_eq_restrict Ω ℝ mInf mΩ _ _ _ μ g s hmInf
                  S.sigmaFinite hs_mInf hInt).symm)
  refine Tendsto.congr' (Filter.Eventually.of_forall fun n ↦ (hRewrite n).symm) ?_
  -- Proof comment: the restricted slice theorem now applies directly.
  simpa [s] using
    (finiteSpanningSlice_condExp_tendstoL1
      (mΩ := mΩ) (μ := μ) (mInf := mInf) hInt hmInf hm_le hm_anti hiInf S k)

/-- The `L¹` mass on a finite partial union is bounded by the sum of
the `L¹` masses on its spanning slices. -/
private lemma finiteSpanningPartialUnion_indicator_le_sum
    {mTrim : MeasurableSpace Ω} (hm : mTrim ≤ mΩ)
    (S : (μ.trim hm).FiniteSpanningSetsIn {s | MeasurableSet[mTrim] s})
    (N : ℕ) {f : Ω → ℝ} (hf : Integrable f μ) :
    eLpNorm ((⋃ k ∈ Finset.range (N + 1), S.set k).indicator f) 1 μ ≤
      Finset.sum (Finset.range (N + 1)) (fun k ↦ eLpNorm ((S.set k).indicator f) 1 μ) := by
  induction N with
  | zero =>
      -- Proof comment: the first partial union consists of the single slice `S.set 0`.
      simp
  | succ N hN =>
      let U : Set Ω := ⋃ k ∈ Finset.range (N + 1), S.set k
      let A : Set Ω := S.set (N + 1)
      have hU : MeasurableSet[mΩ] U :=
        finiteSpanningPartialUnion_measurable (mΩ := mΩ) (μ := μ) (mTrim := mTrim) hm S N
      have hA : MeasurableSet[mΩ] A := hm _ (S.set_mem (N + 1))
      have hUnion :
          (⋃ k ∈ Finset.range (N + 2), S.set k) = U ∪ (A \ U) := by
        -- Proof comment: the next partial union is the old union plus the new slice, with the
        -- overlap removed to make the triangle-inequality step disjoint.
        have hRange :
            Finset.range (N + 2) = insert (N + 1) (Finset.range (N + 1)) := by
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
            (Finset.range_add_one (n := N + 1))
        calc
          (⋃ k ∈ Finset.range (N + 2), S.set k) = A ∪ U := by
            rw [hRange]
            simp [U, A, Finset.notMem_range_self, union_comm, union_left_comm, union_assoc]
          _ = U ∪ (A \ U) := by
            ext ω
            by_cases hωU : ω ∈ U <;> by_cases hωA : ω ∈ A <;> simp [hωU, hωA]
      calc
        eLpNorm ((⋃ k ∈ Finset.range (N + 2), S.set k).indicator f) 1 μ
            = eLpNorm (U.indicator f + (A \ U).indicator f) 1 μ := by
                rw [hUnion, Set.indicator_union_of_disjoint Set.disjoint_sdiff_right]
                rfl
        _ ≤ eLpNorm (U.indicator f) 1 μ + eLpNorm ((A \ U).indicator f) 1 μ := by
              exact eLpNorm_add_le
                (hf.aestronglyMeasurable.indicator hU)
                (hf.aestronglyMeasurable.indicator (hA.diff hU))
                (by norm_num)
        _ ≤ eLpNorm (U.indicator f) 1 μ + eLpNorm (A.indicator f) 1 μ := by
              refine add_le_add le_rfl ?_
              exact eLpNorm_mono fun ω ↦ norm_indicator_le_of_subset Set.diff_subset f ω
        _ ≤
            Finset.sum (Finset.range (N + 1)) (fun k ↦ eLpNorm ((S.set k).indicator f) 1 μ) +
              eLpNorm (A.indicator f) 1 μ := by
                exact add_le_add hN le_rfl
        _ =
            Finset.sum (Finset.range (N + 2)) (fun k ↦ eLpNorm ((S.set k).indicator f) 1 μ) := by
                simp [A, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]

/-- Finite partial unions of the limiting `σ`-algebra inherit the
restricted reverse-Lévy `L¹` convergence. -/
private lemma finiteSpanningPartialUnion_condExp_tendstoL1
    {g : Ω → ℝ} (hInt : Integrable g μ)
    {mInf : MeasurableSpace Ω} (hmInf : mInf ≤ mΩ)
    {m : ℕ → MeasurableSpace Ω}
    (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m)
    (hiInf : (⨅ n : ℕ, m n) = mInf)
    (S : (μ.trim hmInf).FiniteSpanningSetsIn {s | MeasurableSet[mInf] s}) :
    ∀ N : ℕ,
      Tendsto
        (fun n ↦
          eLpNorm
            ((⋃ k ∈ Finset.range (N + 1), S.set k).indicator
              (μ[g | m n] - μ[g | mInf]))
            1 μ)
        atTop (𝓝 0) := by
  intro N
  let bound : ℕ → ℝ≥0∞ := fun n ↦
    Finset.sum (Finset.range (N + 1)) fun k ↦
      eLpNorm ((S.set k).indicator (μ[g | m n] - μ[g | mInf])) 1 μ
  have hBound :
      ∀ n,
        eLpNorm
            ((⋃ k ∈ Finset.range (N + 1), S.set k).indicator
              (μ[g | m n] - μ[g | mInf]))
            1 μ ≤ bound n := by
    intro n
    have hDiffInt : Integrable (μ[g | m n] - μ[g | mInf]) μ :=
      integrable_condExp.sub integrable_condExp
    -- Proof comment: the finite-union term is controlled by the sum of the slice terms by the
    -- preceding partial-union domination lemma.
    simpa [bound] using
      (finiteSpanningPartialUnion_indicator_le_sum
        (mΩ := mΩ) (μ := μ) (mTrim := mInf) hmInf S N hDiffInt)
  have hBoundTendsto : Tendsto bound atTop (𝓝 0) := by
    -- Proof comment: each slice term tends to `0`, and finite sums preserve that convergence.
    simpa [bound] using
      (tendsto_finset_sum (Finset.range (N + 1)) fun k hk ↦
        finiteSpanningSlice_indicator_condExp_tendstoL1
          (mΩ := mΩ) (μ := μ) hInt hmInf hm_le hm_anti hiInf S k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0)) hBoundTendsto
    ?_ ?_
  · intro n
    exact bot_le
  · exact hBound

/-- Conditioning cannot increase the `L¹` mass on an
ambient-measurable indicator slice. -/
private lemma eLpNorm_indicator_condExp_le
    {g : Ω → ℝ} (hInt : Integrable g μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {s : Set Ω} (hs : MeasurableSet[m] s) :
    eLpNorm (s.indicator (μ[g | m])) 1 μ ≤ eLpNorm (s.indicator g) 1 μ := by
  have hsΩ : MeasurableSet[mΩ] s := hm _ hs
  have hIntCond : Integrable (μ[g | m]) μ := by
    simpa using (integrable_condExp : Integrable (μ[g | m]) μ)
  -- Proof comment: rewrite both sides as set integrals of absolute values and apply the
  -- conditional-expectation set-integral contraction.
  calc
    eLpNorm (s.indicator (μ[g | m])) 1 μ
        = ENNReal.ofReal (∫ ω in s, |μ[g | m] ω| ∂μ) := by
            simpa using
              (eLpNorm_indicator_eq_ofReal_setIntegral_abs (mΩ := mΩ) (μ := μ)
                (s := s) (f := μ[g | m]) hsΩ hIntCond)
    _ ≤ ENNReal.ofReal (∫ ω in s, |g ω| ∂μ) := by
          exact ENNReal.ofReal_le_ofReal (MeasureTheory.setIntegral_abs_condExp_le hs g)
    _ = eLpNorm (s.indicator g) 1 μ := by
          simpa using
            (eLpNorm_indicator_eq_ofReal_setIntegral_abs (mΩ := mΩ) (μ := μ)
              (s := s) (f := g) hsΩ hInt).symm

/-- For a decreasing sequence of sub-σ-algebras with σ-finite limit trim, the
conditional expectations of an integrable real function converge in `L¹` to
its conditional expectation onto the infimum. -/
theorem tendsto_eLpNorm_condExp_iInf_of_antitone_of_sigmaFinite
    {m : ℕ → MeasurableSpace Ω} (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m)
    (hmInf : (⨅ n : ℕ, m n) ≤ mΩ) [SigmaFinite (μ.trim hmInf)]
    {g : Ω → ℝ} (hInt : Integrable g μ) :
    Tendsto (fun n ↦ eLpNorm (μ[g | m n] - μ[g | ⨅ n : ℕ, m n]) 1 μ) atTop (𝓝 0) := by
  let mInf := ⨅ n : ℕ, m n
  let S := (μ.trim hmInf).toFiniteSpanningSetsIn
  have hiInf : (⨅ n : ℕ, m n) = mInf := rfl
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hε_third : 0 < ε / 3 := by
    exact ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨N, hN⟩ :=
    (ENNReal.tendsto_atTop_zero.mp
      (tendsto_eLpNorm_indicator_compl_finiteSpanning
        (mΩ := mΩ) (μ := μ) (mTrim := mInf) hmInf S hInt)) (ε / 3) hε_third
  obtain ⟨M, hM⟩ :=
    (ENNReal.tendsto_atTop_zero.mp
      (finiteSpanningPartialUnion_condExp_tendstoL1
        (mΩ := mΩ) (μ := μ) (mInf := mInf) hInt hmInf hm_le hm_anti hiInf S N))
      (ε / 3) hε_third
  refine ⟨M, fun n hn ↦ ?_⟩
  let U : Set Ω := ⋃ k ∈ Finset.range (N + 1), S.set k
  have hU_mInf : MeasurableSet[mInf] U := by
    -- Proof comment: the fixed main part is a finite union of `mInf`-measurable spanning slices.
    exact Finset.measurableSet_biUnion _ fun k hk ↦ S.set_mem k
  have hU : MeasurableSet[mΩ] U := hmInf _ hU_mInf
  have hmInf_le : ∀ n, mInf ≤ m n := by
    intro n
    rw [← hiInf]
    exact iInf_le m n
  have hDiffInt :
      ∀ n, Integrable (μ[g | m n] - μ[g | mInf]) μ := by
    intro n
    exact integrable_condExp.sub integrable_condExp
  have hMainSmall :
      eLpNorm (U.indicator (μ[g | m n] - μ[g | mInf])) 1 μ ≤ ε / 3 :=
    hM n hn
  have hTailSmall : eLpNorm (Uᶜ.indicator g) 1 μ ≤ ε / 3 := by
    exact hN N le_rfl
  have hCond_n_small :
      eLpNorm (Uᶜ.indicator (μ[g | m n])) 1 μ ≤ ε / 3 := by
    exact
      (eLpNorm_indicator_condExp_le (mΩ := mΩ) (μ := μ) hInt
        (hm_le n) (hmInf_le n _ hU_mInf.compl)).trans
        hTailSmall
  have hCond_inf_small :
      eLpNorm (Uᶜ.indicator (μ[g | mInf])) 1 μ ≤ ε / 3 := by
    exact
      (eLpNorm_indicator_condExp_le (mΩ := mΩ) (μ := μ) hInt hmInf hU_mInf.compl).trans
        hTailSmall
  have hTailDiff :
      eLpNorm (Uᶜ.indicator (μ[g | m n] - μ[g | mInf])) 1 μ ≤ ε / 3 + ε / 3 := by
    have hIntCond_n : Integrable (μ[g | m n]) μ := by
      simpa using (integrable_condExp : Integrable (μ[g | m n]) μ)
    have hIntCond_inf : Integrable (μ[g | mInf]) μ := by
      simpa using (integrable_condExp : Integrable (μ[g | mInf]) μ)
    have hAsm_n :
        AEStronglyMeasurable[mΩ] (Uᶜ.indicator (μ[g | m n])) μ :=
      hIntCond_n.aestronglyMeasurable.indicator hU.compl
    have hAsm_inf :
        AEStronglyMeasurable[mΩ] (Uᶜ.indicator (μ[g | mInf])) μ :=
      hIntCond_inf.aestronglyMeasurable.indicator hU.compl
    -- Proof comment: on the complement, the conditional-expectation difference is controlled by
    -- the sum of the two conditional-expectation tails.
    rw [Uᶜ.indicator_sub' (μ[g | m n]) (μ[g | mInf])]
    exact (eLpNorm_sub_le hAsm_n hAsm_inf le_rfl).trans
      (add_le_add hCond_n_small hCond_inf_small)
  have hAsm_tail :
      AEStronglyMeasurable[mΩ] (Uᶜ.indicator (μ[g | m n] - μ[g | mInf])) μ :=
    (hDiffInt n).aestronglyMeasurable.indicator hU.compl
  have hAsm_main :
      AEStronglyMeasurable[mΩ] (U.indicator (μ[g | m n] - μ[g | mInf])) μ :=
    (hDiffInt n).aestronglyMeasurable.indicator hU
  -- Proof comment: split the global difference into the fixed finite main part and the small
  -- complement tail, then combine the two estimates.
  calc
    eLpNorm (μ[g | m n] - μ[g | mInf]) 1 μ
        =
          eLpNorm
            (Uᶜ.indicator (μ[g | m n] - μ[g | mInf]) +
              U.indicator (μ[g | m n] - μ[g | mInf])) 1 μ := by
      congr
      exact (U.indicator_compl_add_self (μ[g | m n] - μ[g | mInf])).symm
    _ ≤
        eLpNorm (Uᶜ.indicator (μ[g | m n] - μ[g | mInf])) 1 μ +
          eLpNorm (U.indicator (μ[g | m n] - μ[g | mInf])) 1 μ := by
      exact eLpNorm_add_le hAsm_tail hAsm_main le_rfl
    _ ≤ (ε / 3 + ε / 3) + ε / 3 := add_le_add hTailDiff hMainSmall
    _ = ε := by simp only [ENNReal.add_thirds]

/-- For a decreasing sequence of sub-σ-algebras with σ-finite limit trim, the
conditional expectations of an integrable real function converge almost surely to
its conditional expectation onto the infimum. -/
theorem tendsto_ae_condExp_iInf_of_antitone_of_sigmaFinite
    {m : ℕ → MeasurableSpace Ω} (hm_le : ∀ n, m n ≤ mΩ) (hm_anti : Antitone m)
    (hmInf : (⨅ n : ℕ, m n) ≤ mΩ) [SigmaFinite (μ.trim hmInf)]
    {g : Ω → ℝ} (hInt : Integrable g μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[g | m n] ω) atTop (𝓝 (μ[g | ⨅ n : ℕ, m n] ω)) := by
  let mInf := ⨅ n : ℕ, m n
  let S := (μ.trim hmInf).toFiniteSpanningSetsIn
  have hPiece (k : ℕ) :
      ∀ᵐ ω ∂μ.restrict (S.set k),
        Tendsto (fun n ↦ μ[g | m n] ω) atTop (𝓝 (μ[g | mInf] ω)) := by
    let s := S.set k
    have hs : MeasurableSet[mInf] s := S.set_mem k
    have hs_fin : μ s < ∞ :=
      finiteSpanningSlice_measure_lt_top (mΩ := mΩ) (μ := μ) hmInf S k
    have hEq (n : ℕ) : (μ.restrict s)[g | m n] =ᵐ[μ.restrict s] μ[g | m n] :=
      @condExp_restrict_ae_eq_restrict Ω ℝ (m n) mΩ _ _ _ μ g s (hm_le n)
        (sigmaFiniteTrim_mono (hm_le n) (iInf_le m n)) (iInf_le m n _ hs) hInt
    have hLimit : (μ.restrict s)[g | mInf] =ᵐ[μ.restrict s] μ[g | mInf] :=
      condExp_restrict_ae_eq_restrict hmInf hs hInt
    have hAe := @tendsto_ae_condExp_iInf_of_antitone Ω mΩ (μ.restrict s)
      (isFiniteMeasure_restrict.2 hs_fin.ne) m hm_le hm_anti g hInt.restrict
    filter_upwards [hAe, ae_all_iff.2 hEq, hLimit] with ω hω hωeq hωlim
    rw [← hωlim]
    exact hω.congr' (Filter.Eventually.of_forall hωeq)
  have hGlobal :
      ∀ᵐ ω ∂μ.restrict (⋃ k : ℕ, S.set k),
        Tendsto (fun n ↦ μ[g | m n] ω) atTop (𝓝 (μ[g | mInf] ω)) :=
    (ae_restrict_iUnion_iff (fun k : ℕ ↦ S.set k) _).2 hPiece
  simpa [S.spanning] using hGlobal

end SigmaFinite

end MeasureTheory
