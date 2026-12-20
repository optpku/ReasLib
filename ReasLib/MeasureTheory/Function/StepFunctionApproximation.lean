/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.StepFunction
public import ReasLib.Analysis.Real.Support
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Step function approximation in Lebesgue Lᵖ

For a compactly supported continuous real function, sampling on a
uniform grid gives a compactly supported step function. A bound on
the oscillation at the grid scale controls the `eLpNorm` error by
that bound times the length of the sampling interval to the power
`1 / p`.

For real `p ≥ 1`, the density of compactly supported continuous
functions extends this approximation to all real-valued Lebesgue
`Lᵖ` functions on the real line.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ReasLib

/-- On a symmetric interval of positive radius containing the topological support of `g` in its
interior, a pointwise modulus at the grid mesh gives a strict Lebesgue `eLpNorm` bound when
the modulus bound times the interval factor is below `ENNReal.ofReal ε`. -/
lemma eLpNorm_sub_sampledStepApprox_lt_of_uniformBound
    {p R c ε : ℝ} (hR : 0 < R) (hc : 0 ≤ c) {g : ℝ → ℝ} {n : ℕ}
    (hsub : tsupport g ⊆ Set.Ioo (-R) R) (hg : AEStronglyMeasurable g volume)
    (hmod : ∀ ⦃x y⦄, x ∈ Set.Icc (-R) R → y ∈ Set.Icc (-R) R →
      dist x y ≤ 2 * R / (n + 1 : ℝ) → dist (g x) (g y) ≤ c)
    (hcε : ENNReal.ofReal c * volume (Set.Icc (-R) R) ^ (1 / (ENNReal.ofReal p).toReal) <
      ENNReal.ofReal ε) :
    eLpNorm (g - sampledStepApprox g R (2 * R / (n + 1 : ℝ)) (n + 1))
      (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  let ρ : ℝ := 2 * R / (n + 1 : ℝ)
  have hρ : 0 < ρ := by
    -- The symmetric interval has positive width, so the chosen mesh is positive.
    dsimp [ρ]
    positivity
  have hdist : ∀ x, dist (g x) (sampledStepApprox g R ρ (n + 1) x) ≤ c := by
    -- The sampled-grid pointwise estimate now matches the fixed interval after endpoint
    -- normalization.
    apply dist_sampledStepApprox_le_of_mesh (g := g) (R := R) (ρ := ρ) (c := c) (N := n + 1) hρ hc
    · simpa [ρ, uniformGridBreakpoint_last_eq_rightEndpoint] using hsub
    · simpa [ρ, uniformGridBreakpoint_last_eq_rightEndpoint] using hmod
  have hsupp_g : Function.support g ⊆ Set.Icc (-R) R := by
    -- Points where `g` is nonzero lie in `tsupport g`, hence inside the fixed interval.
    intro x hx
    exact ⟨le_of_lt (hsub (subset_tsupport g hx)).1, le_of_lt (hsub (subset_tsupport g hx)).2⟩
  have hsupp_step :
      Function.support (sampledStepApprox g R ρ (n + 1)) ⊆ Set.Icc (-R) R := by
    -- The sampled step function has the same fixed compact interval as support container.
    simpa [ρ, uniformGridBreakpoint_last_eq_rightEndpoint] using
      sampledStepApprox_support_subset_interval (g := g) (R := R) (ρ := ρ) (N := n + 1) hρ
  have hnorm_le :
      eLpNorm (g - sampledStepApprox g R ρ (n + 1)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal c * volume (Set.Icc (-R) R) ^ (1 / (ENNReal.ofReal p).toReal) := by
    -- Once both supports are inside `[-R, R]`, the standard `eLpNorm` estimate applies directly.
    have hstep : AEStronglyMeasurable (sampledStepApprox g R ρ (n + 1)) volume :=
      (IsCompactStepFunction.sampled (g := g) (R := R) (ρ := ρ) (N := n + 1) hρ).measurable.aestronglyMeasurable
    exact MeasureTheory.eLpNorm_sub_le_of_dist_bdd (μ := volume) ENNReal.ofReal_ne_top
      (measurableSet_Icc : MeasurableSet (Set.Icc (-R) R)).nullMeasurableSet
      hc (hg.sub hstep) hdist hsupp_g hsupp_step
  simpa [ρ] using lt_of_le_of_lt hnorm_le hcε

/-- For `p ≥ 1` and `ε > 0`, there is a positive error bound whose product with the Lebesgue
interval factor is strictly below `ENNReal.ofReal ε`. -/
private lemma exists_posPointwiseBudget_lt_intervalFactor
    {p R ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    ∃ c > 0,
      ENNReal.ofReal c * volume (Set.Icc (-R) R) ^ (1 / (ENNReal.ofReal p).toReal) <
        ENNReal.ofReal ε := by
  have hp_pos : 0 < p := by
    linarith
  have hexponent_nonneg : 0 ≤ 1 / (ENNReal.ofReal p).toReal := by
    have hp_toReal_pos : 0 < (ENNReal.ofReal p).toReal := by
      simpa [ENNReal.toReal_ofReal hp_pos.le] using hp_pos
    positivity
  have hfactor_top :
      volume (Set.Icc (-R) R) ^ (1 / (ENNReal.ofReal p).toReal) ≠ ⊤ := by
    -- The interval has finite volume, so its `rpow` factor may be converted to a real number.
    exact ENNReal.rpow_ne_top_of_nonneg hexponent_nonneg measure_Icc_lt_top.ne
  set M : ℝ := (volume (Set.Icc (-R) R) ^ (1 / (ENNReal.ofReal p).toReal)).toReal
  obtain ⟨c, hcpos, hcsmall⟩ := exists_pos_mul_lt hε M
  have hM :
      ENNReal.ofReal M = volume (Set.Icc (-R) R) ^ (1 / (ENNReal.ofReal p).toReal) := by
    -- This is the only place where the finite interval factor is rewritten through `toReal`.
    exact ENNReal.ofReal_toReal hfactor_top
  refine ⟨c, hcpos, ?_⟩
  -- The chosen pointwise budget is exactly small enough for the final `eLpNorm` estimate.
  calc
    ENNReal.ofReal c * volume (Set.Icc (-R) R) ^ (1 / (ENNReal.ofReal p).toReal) =
        ENNReal.ofReal c * ENNReal.ofReal M := by rw [← hM]
    _ = ENNReal.ofReal (c * M) := by rw [ENNReal.ofReal_mul hcpos.le]
    _ = ENNReal.ofReal (M * c) := by rw [mul_comm]
    _ < ENNReal.ofReal ε := by
      exact (ENNReal.ofReal_lt_ofReal_iff hε).2 hcsmall

/-- A continuous real function has a positive distance scale on each compact symmetric
interval at which its oscillation is bounded by any prescribed positive tolerance. -/
private lemma exists_uniformDistanceBoundOnIcc_of_continuous
    {g : ℝ → ℝ} (hg_cont : Continuous g) {R c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ ⦃x y⦄,
      x ∈ Set.Icc (-R) R → y ∈ Set.Icc (-R) R →
        dist x y ≤ δ → dist (g x) (g y) ≤ c := by
  have huc : UniformContinuousOn g (Set.Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  obtain ⟨δ, hδpos, hδmod⟩ := (Metric.uniformContinuousOn_iff_le.1 huc) c hc
  refine ⟨δ, hδpos, ?_⟩
  -- The compact-interval modulus is now packaged in the exact shape used by the grid estimate.
  intro x y hx hy hxy
  exact hδmod x hx y hy hxy

/-- For a positive radius, some uniform grid spacing `2 * R / (n + 1)` is smaller than any
prescribed positive distance. -/
private lemma exists_uniformGridMesh_lt_of_pos {R δ : ℝ} (_hR : 0 < R) (hδ : 0 < δ) :
    ∃ n : ℕ, 2 * R / (n + 1 : ℝ) < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / δ)
  have hn' : 2 * R / δ < (n + 1 : ℝ) := by
    exact lt_of_lt_of_le hn (by exact_mod_cast Nat.le_succ n)
  refine ⟨n, ?_⟩
  -- Rewriting the target inequality once keeps the final approximation theorem arithmetic-free.
  refine (div_lt_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).2 ?_
  have hmul : 2 * R < (n + 1 : ℝ) * δ := by
    exact (div_lt_iff₀ hδ).1 hn'
  linarith

/-- For `p ≥ 1`, a compactly supported continuous real function on `ℝ` admits a compact
step-function approximation with Lebesgue `eLpNorm` error below any positive tolerance. -/
theorem IsCompactStepFunction.approx_continuous
    {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ}
    (hg_compact : HasCompactSupport g) (hg_cont : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ,
      IsCompactStepFunction h ∧
        eLpNorm (g - h) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  obtain ⟨R, hR, hsub⟩ := hg_compact.exists_tsupport_subset_Ioo
  obtain ⟨c, hcpos, hcε⟩ := exists_posPointwiseBudget_lt_intervalFactor (R := R) hp hε
  obtain ⟨δ, hδpos, hδmod⟩ :=
    exists_uniformDistanceBoundOnIcc_of_continuous (R := R) hg_cont hcpos
  obtain ⟨n, hmesh_lt⟩ := exists_uniformGridMesh_lt_of_pos (R := R) hR hδpos
  have hmod_mesh :
      ∀ ⦃x y⦄, x ∈ Set.Icc (-R) R → y ∈ Set.Icc (-R) R →
        dist x y ≤ 2 * R / (n + 1 : ℝ) → dist (g x) (g y) ≤ c := by
    -- Any pair in the same grid cell is within the modulus scale, so the pointwise error is `≤ c`.
    intro x y hx hy hxy
    exact hδmod hx hy (le_trans hxy hmesh_lt.le)
  let h : ℝ → ℝ := sampledStepApprox g R (2 * R / (n + 1 : ℝ)) (n + 1)
  have hh_step : IsCompactStepFunction h := by
    -- Positive mesh puts the sampled approximation in the required step-function normal form.
    simpa [h] using IsCompactStepFunction.sampled (g := g) (R := R)
      (ρ := 2 * R / (n + 1 : ℝ)) (N := n + 1) (by positivity)
  have hnorm :
      eLpNorm (g - h) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
    -- The fixed-interval closing lemma packages the sampled-grid support and norm bookkeeping.
    simpa [h] using
      eLpNorm_sub_sampledStepApprox_lt_of_uniformBound (p := p) (R := R) (c := c) (ε := ε)
        hR hcpos.le (g := g) (n := n) hsub hg_cont.aestronglyMeasurable hmod_mesh hcε
  exact ⟨h, hh_step, hnorm⟩

/-- For `p ≥ 1`, a compactly supported continuous real function admits a step-function
approximation with Lebesgue `eLpNorm` error below any positive tolerance. -/
lemma exists_stepFunction_eLpNorm_sub_lt_of_hasCompactSupport_continuous
    {p : ℝ} (hp : 1 ≤ p) {g : ℝ → ℝ}
    (hg_compact : HasCompactSupport g) (hg_cont : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ,
      IsStepFunction h ∧
        eLpNorm (g - h) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  obtain ⟨h, hh, hnorm⟩ := IsCompactStepFunction.approx_continuous hp hg_compact hg_cont hε
  exact ⟨h, hh.isStepFunction, hnorm⟩

/-- The Lebesgue `eLpNorm` distance at an exponent at least one is bounded by the sum
of the distances through any almost everywhere strongly measurable intermediate function,
when both endpoints are also almost everywhere strongly measurable. -/
private lemma eLpNorm_sub_le_of_intermediate
    {p : ℝ} {f g h : ℝ → ℝ} (hp : 1 ≤ ENNReal.ofReal p)
    (_hf : AEStronglyMeasurable f volume) (_hg : AEStronglyMeasurable g volume)
    (_hh : AEStronglyMeasurable h volume) :
    eLpNorm (f - h) (ENNReal.ofReal p) volume ≤
      eLpNorm (f - g) (ENNReal.ofReal p) volume +
        eLpNorm (g - h) (ENNReal.ofReal p) volume := by
  have hdecomp : f - h = (f - g) + (g - h) := by
    funext x
    simp [sub_eq_add_neg, add_assoc, add_left_comm]
  calc
    eLpNorm (f - h) (ENNReal.ofReal p) volume =
        eLpNorm ((f - g) + (g - h)) (ENNReal.ofReal p) volume := by
          rw [hdecomp]
    _ ≤
        eLpNorm (f - g) (ENNReal.ofReal p) volume +
          eLpNorm (g - h) (ENNReal.ofReal p) volume := by
          exact MeasureTheory.eLpNorm_add_le hp

/-- For real `p ≥ 1`, every real-valued Lebesgue `L^p` function on `ℝ` can be approximated
to any positive tolerance in `eLpNorm` by a compact real step function. -/
theorem IsCompactStepFunction.approx_memLp
    {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ,
      IsCompactStepFunction h ∧
        eLpNorm (f - h) (ENNReal.ofReal p) volume < ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := by
    linarith
  have hp' : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  have hε₂enn : ENNReal.ofReal (ε / 2) ≠ 0 := by
    intro hzero
    have hle : ε / 2 ≤ 0 := (ENNReal.ofReal_eq_zero).1 hzero
    linarith
  obtain ⟨g, hg_compact, hfg_le, hg_cont, _hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le ENNReal.ofReal_ne_top hε₂enn
  obtain ⟨h, hh_step, hgh_lt⟩ :=
    IsCompactStepFunction.approx_continuous hp hg_compact
      hg_cont hε₂
  have htriangle :
      eLpNorm (f - h) (ENNReal.ofReal p) volume ≤
        eLpNorm (f - g) (ENNReal.ofReal p) volume +
          eLpNorm (g - h) (ENNReal.ofReal p) volume := by
    exact eLpNorm_sub_le_of_intermediate hp' hf.aestronglyMeasurable
      hg_cont.aestronglyMeasurable hh_step.measurable.aestronglyMeasurable
  have hsum_lt :
      eLpNorm (f - h) (ENNReal.ofReal p) volume <
        ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    have hfg_ne_top : eLpNorm (f - g) (ENNReal.ofReal p) volume ≠ ⊤ := by
      exact ne_of_lt (lt_of_le_of_lt hfg_le ENNReal.ofReal_lt_top)
    exact lt_of_le_of_lt htriangle
      (ENNReal.add_lt_add_of_le_of_lt hfg_ne_top hfg_le hgh_lt)
  have hhalf_add :
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hε₂.le hε₂.le]
    congr
    linarith
  exact ⟨h, hh_step, hhalf_add ▸ hsum_lt⟩

end ReasLib
