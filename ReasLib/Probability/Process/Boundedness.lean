/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Bounded continuous-time processes

A deterministic bound controls every path, while a pathwise bound can depend
on the sample point. A deterministic bound can also hold outside a single
null set uniformly over time. These bounds give integrability or uniform
integrability of measurable time slices under the stated finite-measure
hypotheses. Stopping preserves a deterministic bound, and stopping a
continuous path before a fixed horizon makes it bounded.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

/-- A real-valued continuous-time process is bounded if a single deterministic constant bounds all
sample paths in absolute value at all times. -/
def IsBoundedProcess (X : NNReal → Ω → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : NNReal, ∀ ω : Ω, |X t ω| ≤ C

/-- A real-valued continuous-time process is pathwise bounded if each sample path is bounded by
some sample-dependent constant in absolute value. -/
def IsPathwiseBoundedProcess (X : NNReal → Ω → ℝ) : Prop :=
  ∀ ω : Ω, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : NNReal, |X t ω| ≤ C

/-- A bounded process is, in particular, pathwise bounded. -/
theorem IsBoundedProcess.isPathwiseBounded {X : NNReal → Ω → ℝ}
    (hX : IsBoundedProcess X) :
    IsPathwiseBoundedProcess X := by
  rcases hX with ⟨C, hC_nonneg, hC⟩
  intro ω
  exact ⟨C, hC_nonneg, fun t ↦ hC t ω⟩

/-- If `σ` is bounded above by the deterministic horizon `T`, then
stopping a continuous process at `σ` produces pathwise bounded sample paths. -/
lemma isPathwiseBoundedProcess_stoppedProcess_of_le_const
    {X : NNReal → Ω → ℝ} (hX_cont : ∀ ω : Ω, Continuous fun t : NNReal ↦ X t ω)
    {σ : Ω → ENNReal} (T : NNReal) (hσ_le : ∀ ω, σ ω ≤ (T : ENNReal)) :
    IsPathwiseBoundedProcess (stoppedProcess X σ) := by
  intro ω
  obtain ⟨C, hC⟩ :
      ∃ C : ℝ, ∀ s ∈ Set.Icc (0 : NNReal) T, ‖X s ω‖ ≤ C :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : NNReal) T)).exists_bound_of_continuousOn
      (hX_cont ω).continuousOn
  have hC_nonneg : 0 ≤ C := by
    have hzero_mem : (0 : NNReal) ∈ Set.Icc (0 : NNReal) T := by
      constructor
      · rfl
      · exact bot_le
    exact le_trans (norm_nonneg _) (hC 0 hzero_mem)
  refine ⟨C, hC_nonneg, ?_⟩
  intro t
  have hmem :
      ((min (t : ENNReal) (σ ω)).untopA : NNReal) ∈ Set.Icc (0 : NNReal) T := by
    constructor
    · exact bot_le
    · have hleENN : min (t : ENNReal) (σ ω) ≤ (T : ENNReal) :=
        le_trans (min_le_right _ _) (hσ_le ω)
      have hfinite : min (t : ENNReal) (σ ω) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
      have hEq :
          (((min (t : ENNReal) (σ ω)).untopA : NNReal) : ENNReal) =
            min (t : ENNReal) (σ ω) := by
        rw [WithTop.untopA_eq_untop hfinite]
        exact WithTop.coe_untop (min (t : ENNReal) (σ ω)) hfinite
      have hleUntop :
          (((min (t : ENNReal) (σ ω)).untopA : NNReal) : ENNReal) ≤ (T : ENNReal) := by
        exact le_of_eq_of_le hEq hleENN
      exact_mod_cast hleUntop
  -- Proof comment: every stopped value is the original path evaluated at a time in `[0,T]`.
  exact
    hC ((min (t : ENNReal) (σ ω)).untopA) hmem

section

variable [MeasurableSpace Ω]

/-- One deterministic constant bounds the absolute value of `M t ω` at every nonnegative time
outside a single `μ`-null set. -/
def BoundedInTimeAe (μ : Measure Ω) (M : NNReal → Ω → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ t : NNReal, |M t ω| ≤ C

/-- A deterministic time-uniform almost-sure bound can be replaced by a nonnegative bound
on the same set of sample paths. -/
lemma boundedInTimeAe_exists_nonneg_bound
    {μ : Measure Ω} {M : NNReal → Ω → ℝ} (hbounded : BoundedInTimeAe μ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ, ∀ t : NNReal, |M t ω| ≤ C := by
  rcases hbounded with ⟨C, hC⟩
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC] with ω hω
  intro t
  exact le_trans (hω t) (le_max_left _ _)

/-- For a finite measure, an almost-everywhere strongly measurable time slice of a process
with a deterministic time-uniform almost-sure bound is integrable. -/
lemma integrable_at_time_of_boundedInTimeAe
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : NNReal → Ω → ℝ} (u : NNReal)
    (hbounded : BoundedInTimeAe μ M) (hMeas : AEStronglyMeasurable (M u) μ) :
    Integrable (M u) μ := by
  rcases boundedInTimeAe_exists_nonneg_bound hbounded with ⟨C, _, hC⟩
  -- Compare the time slice to the constant dominating function.
  refine Integrable.mono' (integrable_const C) hMeas ?_
  filter_upwards [hC] with ω hω
  simpa [Real.norm_eq_abs] using hω u

variable {μ : Measure Ω}

/-- A deterministic bound on every path gives a time-uniform almost-sure bound. -/
lemma boundedInTimeAe_of_boundedProcess
    {X : NNReal → Ω → ℝ} (hbounded : IsBoundedProcess X) :
    BoundedInTimeAe μ X := by
  rcases hbounded with ⟨C, _, hC⟩
  exact ⟨C, Filter.Eventually.of_forall fun ω t ↦ hC t ω⟩

/-- Over a finite measure, deterministically bounded time slices that are almost everywhere
strongly measurable form a uniformly integrable family. -/
lemma uniformIntegrable_of_boundedProcess
    [IsFiniteMeasure μ] {X : NNReal → Ω → ℝ} (hX_meas : ∀ t : NNReal, AEStronglyMeasurable (X t) μ)
    (hbounded : IsBoundedProcess X) :
    UniformIntegrable X 1 μ := by
  rcases hbounded with ⟨C, _, hC⟩
  let g : Ω → ℝ := fun _ ↦ C
  have hg : Integrable g μ := integrable_const C
  have hdom : ∀ t : NNReal, ∀ᵐ ω ∂μ, |X t ω| ≤ g ω := by
    intro t
    exact Filter.Eventually.of_forall fun ω ↦ hC t ω
  have hconst : UniformIntegrable (fun _ : NNReal ↦ g) 1 μ :=
    uniformIntegrable_const le_rfl (by simp) (memLp_one_iff_integrable.2 hg)
  refine ⟨hX_meas, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := hconst.2.1 hε
    refine ⟨δ, hδ, fun t s hs hμs ↦ ?_⟩
    refine (eLpNorm_mono_ae ?_).trans (hδ_bound t s hs hμs)
    filter_upwards [hdom t] with ω hω
    by_cases hmem : ω ∈ s
    · simpa [Set.indicator_of_mem, hmem, Real.norm_eq_abs] using (show |X t ω| ≤ |g ω| from hω.trans (le_abs_self _))
    · simp [Set.indicator_of_notMem, hmem]
  · rcases hconst.2.2 with ⟨K, hK⟩
    refine ⟨K, fun t ↦ ?_⟩
    exact (eLpNorm_mono_ae ((hdom t).mono fun ω hω ↦ by
      simpa only [Real.norm_eq_abs] using hω.trans (le_abs_self _))).trans (hK t)

end

/-- Stopping preserves a deterministic bound on every path at all times. -/
lemma isBoundedProcess_stoppedProcess
    {X : NNReal → Ω → ℝ} (hbounded : IsBoundedProcess X) {σ : Ω → ENNReal} :
    IsBoundedProcess (stoppedProcess X σ) := by
  rcases hbounded with ⟨C, hC_nonneg, hC⟩
  refine ⟨C, hC_nonneg, ?_⟩
  intro t ω
  -- Proof comment: a stopped value is the original process at the clipped time
  -- `min t σ(ω)`.
  exact hC ((min (t : ENNReal) (σ ω)).untopA) ω

end ProbabilityTheory
