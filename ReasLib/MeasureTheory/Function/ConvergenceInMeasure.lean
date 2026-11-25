module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Dirac

@[expose] public section

open Filter
open scoped ENNReal Topology

namespace MeasureTheory

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {β : Type v} [PseudoMetricSpace β]

/-- A sequence `fₙ : Ω → β` converges to `f` in local `μ`-measure if it
converges in the canonical mathlib sense for every restricted finite measure `μ.restrict A` with
`μ A < ∞`. For a probability measure, this is convergence in probability. -/
abbrev TendstoInMeasureOnFiniteMeasureSets
    (μ : Measure Ω) (fSeq : ℕ → Ω → β) (f : Ω → β) : Prop :=
  ∀ A, μ A < ∞ → TendstoInMeasure (μ.restrict A) fSeq atTop f

/-- A sequence `fₙ : Ω → β` is Cauchy in local `μ`-measure if, on every restricted finite measure
`μ.restrict A`, the pairwise deviation measures tend to `0` along `atTop ×ˢ atTop`. -/
abbrev CauchyInMeasureOnFiniteMeasureSets
    (μ : Measure Ω) (fSeq : ℕ → Ω → β) : Prop :=
  ∀ A, μ A < ∞ →
    ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun p : ℕ × ℕ ↦
          (μ.restrict A) {ω | ε < dist (fSeq p.1 ω) (fSeq p.2 ω)})
        (atTop ×ˢ atTop) (𝓝 0)

/-- On a σ-finite measure space, if a sequence of functions into a metric space converges
in measure on every finite-measure restriction to both `f` and `g`, then `f` and `g`
agree almost everywhere for the original measure. -/
theorem ae_eq_of_tendstoInMeasureOnFiniteMeasureSets
    {E : Type v} [MetricSpace E]
    (μ : Measure Ω) [SigmaFinite μ] {fSeq : ℕ → Ω → E} {f g : Ω → E}
    (hf : TendstoInMeasureOnFiniteMeasureSets μ fSeq f)
    (hg : TendstoInMeasureOnFiniteMeasureSets μ fSeq g) :
    f =ᵐ[μ] g := by
  -- Sigma-finiteness extends almost-everywhere equality on the finite-measure restrictions
  -- to the original measure. Uniqueness of the limit in measure gives equality on each restriction.
  change ∀ᵐ ω ∂μ, f ω = g ω
  refine ae_of_forall_measure_lt_top_ae_restrict (fun ω ↦ f ω = g ω) ?_
  intro s _hs hμs
  exact tendstoInMeasure_ae_unique (hf s hμs) (hg s hμs)

/-- The measurable-set formulation of local convergence in measure is recovered by replacing a set
with its measurable hull, since this does not change the restricted finite measure. -/
theorem tendstoInMeasureOnFiniteMeasureSets_iff_forall_measurable
    (μ : Measure Ω) {fSeq : ℕ → Ω → β} {f : Ω → β} :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f ↔
      ∀ A, MeasurableSet A → μ A < ∞ → TendstoInMeasure (μ.restrict A) fSeq atTop f := by
  refine ⟨fun h A _hA hA_fin ↦ h A hA_fin, fun h A hA_fin ↦ ?_⟩
  simpa [Measure.restrict_toMeasurable hA_fin.ne] using
    h (toMeasurable μ A) (measurableSet_toMeasurable μ A)
      (by simpa [measure_toMeasurable] using hA_fin)

/-- For a measurable sequence into a second-countable pseudometric space with its Borel
measurable space, the local Cauchy condition is equivalent to testing intersection measures
on measurable sets of finite measure. A measurable hull preserves the finite restriction. -/
theorem cauchyInMeasureOnFiniteMeasureSets_iff_measurable
    (μ : Measure Ω) {fSeq : ℕ → Ω → β}
    [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    (hSeq : ∀ n, Measurable (fSeq n)) :
    CauchyInMeasureOnFiniteMeasureSets μ fSeq ↔
      ∀ A, MeasurableSet A → μ A < ∞ →
        ∀ ε : ℝ, 0 < ε →
          Tendsto
            (fun p : ℕ × ℕ ↦
              μ (A ∩ {ω | ε < dist (fSeq p.1 ω) (fSeq p.2 ω)}))
            (atTop ×ˢ atTop) (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · intro h A hA hA_fin ε hε
    simpa only [Measure.restrict_apply' hA, Set.inter_comm] using h A hA_fin ε hε
  · intro h A hA_fin ε hε
    have h_hull := measurableSet_toMeasurable μ A
    have h_fin : μ (toMeasurable μ A) < ∞ := by
      simpa only [measure_toMeasurable] using hA_fin
    rw [← Measure.restrict_toMeasurable hA_fin.ne]
    simpa only [Measure.restrict_apply' h_hull, Set.inter_comm] using h _ h_hull h_fin ε hε

/-- On a finite measure space, the local notion of convergence in `μ`-measure agrees
with mathlib's canonical `MeasureTheory.TendstoInMeasure`. -/
theorem tendstoInMeasureOnFiniteMeasureSets_iff_mathlib_tendstoInMeasure
    (μ : Measure Ω) [IsFiniteMeasure μ] {fSeq : ℕ → Ω → β} {f : Ω → β} :
    TendstoInMeasureOnFiniteMeasureSets μ fSeq f ↔
      TendstoInMeasure μ fSeq atTop f := by
  refine ⟨fun h ↦ ?_, fun h A _hA_fin ↦ ?_⟩
  · simpa [TendstoInMeasureOnFiniteMeasureSets, Measure.restrict_univ] using
      h Set.univ (measure_lt_top μ Set.univ)
  · rw [tendstoInMeasure_iff_dist] at h ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε)
      (fun _ ↦ zero_le) ?_
    intro n
    exact Measure.restrict_apply_le A {ω | ε ≤ dist (fSeq n ω) (f ω)}

-- Restrict the convergence-in-measure statement to the singleton `{ω}`. The restricted
-- measure is `μ {ω} • Measure.dirac ω`, so every deviation set containing `ω` has restricted
-- measure `μ {ω}`. As the restricted deviation measures tend to zero, each positive
-- threshold eventually gives a deviation set that excludes `ω`.
/-- For a finite measure, convergence in measure implies pointwise convergence at every
point whose singleton has nonzero measure. -/
private theorem tendsto_at_of_tendstoInMeasure_of_singleton_ne_zero
    (μ : Measure Ω) [IsFiniteMeasure μ] {fSeq : ℕ → Ω → β} {f : Ω → β} {ω : Ω}
    (h_tendsto : TendstoInMeasure μ fSeq atTop f)
    (hω : μ {ω} ≠ 0) :
    Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  have h_restrict : TendstoInMeasure (μ.restrict {ω}) fSeq atTop f := by
    rw [tendstoInMeasure_iff_dist] at h_tendsto ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h_tendsto ε hε)
      (fun _ ↦ zero_le) ?_
    intro n
    exact Measure.restrict_apply_le {ω} {x | ε ≤ dist (fSeq n x) (f x)}
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 ((tendstoInMeasure_iff_dist.1 h_restrict) ε hε))
    (μ {ω} / 2) (ENNReal.half_pos hω)
  refine ⟨N, fun n hn ↦ ?_⟩
  by_contra hdist
  have hmem : ω ∈ {x | ε ≤ dist (fSeq n x) (f x)} := not_lt.mp hdist
  have hdirac :
      (Measure.dirac ω) {x | ε ≤ dist (fSeq n x) (f x)} = 1 :=
    Measure.dirac_apply_of_mem hmem
  have h_le : μ {ω} ≤ μ {ω} / 2 := by
    simpa only [Measure.restrict_singleton, Measure.smul_apply, hdirac, smul_eq_mul, mul_one]
      using hN n hn
  exact not_le_of_gt (ENNReal.half_lt_self hω (measure_ne_top μ {ω})) h_le

/-- On a countable probability space, convergence in probability of a sequence into a
pseudometric space implies almost-everywhere convergence of the whole sequence. -/
theorem TendstoInMeasure.tendsto_ae_of_countable
    [Countable Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {fSeq : ℕ → Ω → β} {f : Ω → β}
    (h_tendsto : TendstoInMeasure P fSeq atTop f) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ fSeq n ω) atTop (𝓝 (f ω)) := by
  -- Countability reduces the almost-everywhere claim to points of nonzero singleton mass.
  rw [ae_iff_of_countable]
  intro ω hω
  exact tendsto_at_of_tendstoInMeasure_of_singleton_ne_zero P h_tendsto hω

end MeasureTheory
