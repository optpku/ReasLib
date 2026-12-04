module

public import ReasLib.Probability.Martingale.PartialSum
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Probability.HasLaw
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

/-!
# Almost-sure martingale convergence with unbounded square variation

The construction uses independent symmetric increments. At step `n` an increment is
nonzero with probability `4^(-(n+1))` and then has magnitude `2^(n+1)`. The probabilities
are summable, so the partial sums stabilize almost surely. Each increment has second
moment one, so the predictable square variation at time `n` equals `n` almost surely.

This gives a martingale that converges almost surely and is square-integrable at every
fixed time, with almost surely unbounded predictable square variation.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

open Filter MeasureTheory ProbabilityTheory
open MeasureTheory.Filtration
open scoped ENNReal ProbabilityTheory Topology

open scoped BigOperators

namespace MeasureTheory.Martingale

universe u

noncomputable section

/-- The sample space is the real-valued path space indexed by
`ULift ℕ`, so it lives in universe `u`. -/
private abbrev Omega0 : Type u := ULift ℕ → ℝ

/-- The `n`th rare-jump probability is `4 ^ -(n + 1)`. -/
private noncomputable def sparseJumpWeight (n : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ (n + 1)

/-- The `n`th jump size is `2 ^ (n + 1)`. -/
private noncomputable def sparseJumpAmplitude (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (n + 1)

/-- The `n`th increment law puts mass `1 - 4 ^ -(n + 1)` at `0` and
the remaining mass equally at `± 2 ^ (n + 1)`. -/
private noncomputable def sparseJumpMarginal (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - sparseJumpWeight n) • Measure.dirac 0 +
    ENNReal.ofReal (sparseJumpWeight n / 2) • Measure.dirac (sparseJumpAmplitude n) +
      ENNReal.ofReal (sparseJumpWeight n / 2) • Measure.dirac (-(sparseJumpAmplitude n))

/-- The rare-jump probability is nonnegative. -/
private theorem sparseJumpWeight_nonneg (n : ℕ) :
    0 ≤ sparseJumpWeight n := by
  -- Proof comment: `4 ^ -(n + 1)` is a nonnegative power of a nonnegative number.
  have hbase_nonneg : 0 ≤ (4 : ℝ)⁻¹ := by positivity
  exact pow_nonneg hbase_nonneg (n + 1)

/-- The rare-jump probability never exceeds `1`. -/
private theorem sparseJumpWeight_le_one (n : ℕ) :
    sparseJumpWeight n ≤ 1 := by
  -- Proof comment: the base `4⁻¹ = 1 / 4` lies in `[0, 1]`, so every natural power does too.
  have hbase_nonneg : 0 ≤ (4 : ℝ)⁻¹ := by positivity
  have hbase_le_one : (4 : ℝ)⁻¹ ≤ 1 := by norm_num
  simpa [sparseJumpWeight] using
    (pow_le_one₀ hbase_nonneg hbase_le_one : (4 : ℝ)⁻¹ ^ (n + 1) ≤ 1)

/-- The mass left at `0` is nonnegative. -/
private theorem sparseJumpZeroWeight_nonneg (n : ℕ) :
    0 ≤ 1 - sparseJumpWeight n := by
  -- Proof comment: the zero mass is the complement of the rare-jump probability.
  exact sub_nonneg.mpr (sparseJumpWeight_le_one n)

/-- Each sparse-jump marginal is a probability measure. -/
private theorem sparseJumpMarginal_isProbability (n : ℕ) :
    IsProbabilityMeasure (sparseJumpMarginal n) := by
  -- Proof comment: the three atomic weights add up to `1`.
  refine ⟨?_⟩
  have hzero_nonneg : 0 ≤ 1 - sparseJumpWeight n := sparseJumpZeroWeight_nonneg n
  have hside_nonneg : 0 ≤ sparseJumpWeight n / 2 := by
    exact div_nonneg (sparseJumpWeight_nonneg n) (by norm_num)
  have hside_sum_nonneg : 0 ≤ sparseJumpWeight n / 2 + sparseJumpWeight n / 2 := by
    nlinarith
  have hside_add :
      ENNReal.ofReal (sparseJumpWeight n / 2) + ENNReal.ofReal (sparseJumpWeight n / 2) =
        ENNReal.ofReal (sparseJumpWeight n / 2 + sparseJumpWeight n / 2) := by
    exact (ENNReal.ofReal_add hside_nonneg hside_nonneg).symm
  calc
    sparseJumpMarginal n Set.univ =
        ENNReal.ofReal (1 - sparseJumpWeight n) +
          ENNReal.ofReal (sparseJumpWeight n / 2) +
            ENNReal.ofReal (sparseJumpWeight n / 2) := by
          simp [sparseJumpMarginal, add_assoc]
    _ = ENNReal.ofReal (1 - sparseJumpWeight n) +
          ENNReal.ofReal (sparseJumpWeight n / 2 + sparseJumpWeight n / 2) := by
          rw [add_assoc, hside_add]
    _ = ENNReal.ofReal
          ((1 - sparseJumpWeight n) + (sparseJumpWeight n / 2 + sparseJumpWeight n / 2)) := by
          rw [← ENNReal.ofReal_add hzero_nonneg hside_sum_nonneg]
    _ = 1 := by
          have hweights :
              (1 - sparseJumpWeight n) + (sparseJumpWeight n / 2 + sparseJumpWeight n / 2) =
                (1 : ℝ) := by
            ring
          rw [hweights]
          norm_num

/-- Every strongly measurable real function is integrable against the
three-point sparse-jump marginal. -/
private theorem integrable_sparseJumpMarginal (n : ℕ) {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    Integrable f (sparseJumpMarginal n) := by
  -- Proof comment: each Dirac component is integrable, and finite sums preserve integrability.
  have h0 :
      Integrable f (ENNReal.ofReal (1 - sparseJumpWeight n) • Measure.dirac 0) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h1 :
      Integrable f
        (ENNReal.ofReal (sparseJumpWeight n / 2) • Measure.dirac (sparseJumpAmplitude n)) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h2 :
      Integrable f
        (ENNReal.ofReal (sparseJumpWeight n / 2) • Measure.dirac (-(sparseJumpAmplitude n))) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  simpa [sparseJumpMarginal] using
    (integrable_add_measure).2 ⟨(integrable_add_measure).2 ⟨h0, h1⟩, h2⟩

/-- Integrating against the sparse-jump marginal reduces to the
corresponding three-point weighted average. -/
private theorem integral_sparseJumpMarginal (n : ℕ) {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ x, f x ∂sparseJumpMarginal n =
      (1 - sparseJumpWeight n) * f 0 +
        (sparseJumpWeight n / 2) * f (sparseJumpAmplitude n) +
          (sparseJumpWeight n / 2) * f (-(sparseJumpAmplitude n)) := by
  -- Proof comment: expand the finite measure into its three Dirac components and evaluate each
  -- integral explicitly.
  have h0 :
      Integrable f (ENNReal.ofReal (1 - sparseJumpWeight n) • Measure.dirac 0) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h1 :
      Integrable f
        (ENNReal.ofReal (sparseJumpWeight n / 2) • Measure.dirac (sparseJumpAmplitude n)) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h2 :
      Integrable f
        (ENNReal.ofReal (sparseJumpWeight n / 2) • Measure.dirac (-(sparseJumpAmplitude n))) := by
    refine (integrable_dirac' hf ?_).smul_measure ?_
    · simp
    · simp
  have h01 :
      Integrable f
        (ENNReal.ofReal (1 - sparseJumpWeight n) • Measure.dirac 0 +
          ENNReal.ofReal (sparseJumpWeight n / 2) • Measure.dirac (sparseJumpAmplitude n)) := by
    exact (integrable_add_measure).2 ⟨h0, h1⟩
  rw [sparseJumpMarginal, integral_add_measure h01 h2, integral_add_measure h0 h1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac' f 0 hf, integral_dirac' f (sparseJumpAmplitude n) hf,
    integral_dirac' f (-(sparseJumpAmplitude n)) hf]
  have hzero_nonneg : 0 ≤ 1 - sparseJumpWeight n := sparseJumpZeroWeight_nonneg n
  have hside_nonneg : 0 ≤ sparseJumpWeight n / 2 := by
    exact div_nonneg (sparseJumpWeight_nonneg n) (by norm_num)
  simp [ENNReal.toReal_ofReal hzero_nonneg, ENNReal.toReal_ofReal hside_nonneg, add_assoc]

/-- The sparse-jump marginal belongs to `L²`. -/
private theorem sparseJumpMarginal_memLp_two (n : ℕ) :
    MemLp id 2 (sparseJumpMarginal n) := by
  -- Proof comment: the square function is integrable because the law has finite support.
  exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2
    (integrable_sparseJumpMarginal n (f := fun x : ℝ ↦ x ^ (2 : ℕ)) (by fun_prop))

/-- The sparse-jump marginal is centered. -/
private theorem sparseJumpMarginal_mean_zero (n : ℕ) :
    ∫ x, x ∂sparseJumpMarginal n = 0 := by
  -- Proof comment: the positive and negative atoms have equal masses and opposite values.
  calc
    ∫ x, x ∂sparseJumpMarginal n =
        (1 - sparseJumpWeight n) * (0 : ℝ) +
          (sparseJumpWeight n / 2) * sparseJumpAmplitude n +
            (sparseJumpWeight n / 2) * (-(sparseJumpAmplitude n)) := by
          simpa using integral_sparseJumpMarginal n (f := fun x : ℝ ↦ x) stronglyMeasurable_id
    _ = 0 := by
          ring

/-- The sparse-jump marginal has unit second moment. -/
private theorem sparseJumpMarginal_secondMoment (n : ℕ) :
    ∫ x, x ^ (2 : ℕ) ∂sparseJumpMarginal n = 1 := by
  have hamp_sq :
      (sparseJumpAmplitude n) ^ (2 : ℕ) = (4 : ℝ) ^ (n + 1) := by
    -- Proof comment: squaring `2 ^ (n + 1)` yields `4 ^ (n + 1)`.
    calc
      (sparseJumpAmplitude n) ^ (2 : ℕ) = ((2 : ℝ) ^ (n + 1)) ^ (2 : ℕ) := by
        rfl
      _ = (2 : ℝ) ^ ((n + 1) * 2) := by
        rw [pow_mul]
      _ = (2 : ℝ) ^ (2 * (n + 1)) := by ring_nf
      _ = ((2 : ℝ) ^ (2 : ℕ)) ^ (n + 1) := by
        rw [← pow_mul]
      _ = (4 : ℝ) ^ (n + 1) := by norm_num
  calc
    ∫ x, x ^ (2 : ℕ) ∂sparseJumpMarginal n =
        (sparseJumpWeight n / 2) * (sparseJumpAmplitude n) ^ (2 : ℕ) +
          (sparseJumpWeight n / 2) * (-(sparseJumpAmplitude n)) ^ (2 : ℕ) := by
          rw [integral_sparseJumpMarginal n (f := fun x : ℝ ↦ x ^ (2 : ℕ)) (by fun_prop)]
          ring
    _ = (sparseJumpWeight n / 2) * (4 : ℝ) ^ (n + 1) +
          (sparseJumpWeight n / 2) * (4 : ℝ) ^ (n + 1) := by
          have hneg_sq :
              (-(sparseJumpAmplitude n)) ^ (2 : ℕ) = (sparseJumpAmplitude n) ^ (2 : ℕ) := by
            ring
          rw [hamp_sq, hneg_sq, hamp_sq]
    _ = sparseJumpWeight n * (4 : ℝ) ^ (n + 1) := by ring
    _ = ((4 : ℝ)⁻¹ * 4) ^ (n + 1) := by
          rw [show sparseJumpWeight n = (4 : ℝ)⁻¹ ^ (n + 1) by rfl, ← mul_pow]
    _ = 1 := by
          norm_num

/-- The sparse-jump marginal has geometric first absolute moment
`(1 / 2) ^ (n + 1)`. -/
private theorem sparseJumpMarginal_normMoment (n : ℕ) :
    ∫ x, ‖x‖ ∂sparseJumpMarginal n = (1 / 2 : ℝ) ^ (n + 1) := by
  have hamp_nonneg : 0 ≤ sparseJumpAmplitude n := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (n + 1) := by positivity
    exact hpow_nonneg
  calc
    ∫ x, ‖x‖ ∂sparseJumpMarginal n =
        (sparseJumpWeight n / 2) * sparseJumpAmplitude n +
          (sparseJumpWeight n / 2) * sparseJumpAmplitude n := by
          rw [integral_sparseJumpMarginal n (f := fun x : ℝ ↦ ‖x‖) (by fun_prop)]
          simp [Real.norm_eq_abs, abs_of_nonneg hamp_nonneg]
    _ = sparseJumpWeight n * sparseJumpAmplitude n := by ring
    _ = (1 / 2 : ℝ) ^ (n + 1) := by
          unfold sparseJumpWeight sparseJumpAmplitude
          rw [← mul_pow]
          norm_num

/-- The sparse-jump product family is indexed by `ULift ℕ`. -/
private noncomputable def sparseJumpFamily : ULift ℕ → Measure ℝ :=
  fun i ↦ sparseJumpMarginal i.down

/-- Every coordinate marginal in the product law is a probability
measure. -/
private instance sparseJumpFamily_isProbability (i : ULift ℕ) :
    IsProbabilityMeasure (sparseJumpFamily i) :=
  sparseJumpMarginal_isProbability i.down

/-- The path law is the infinite product of the sparse-jump
marginals. -/
private noncomputable def sparseJumpMeasure : Measure Omega0 :=
  Measure.infinitePi sparseJumpFamily

/-- The sparse-jump product law is a probability measure. -/
private instance sparseJumpMeasure_isProbability :
    IsProbabilityMeasure sparseJumpMeasure := by
  change IsProbabilityMeasure (Measure.infinitePi sparseJumpFamily)
  infer_instance

/-- The `n`th increment reads the `ULift.up n` coordinate of the path.
-/
private def sparseIncrement (n : ℕ) : Omega0 → ℝ :=
  fun ω ↦ ω (ULift.up n)

/-- Each sparse increment is measurable. -/
private theorem sparseIncrement_measurable (n : ℕ) :
    Measurable (sparseIncrement.{u} n) := by
  -- Proof comment: coordinate projections on a product measurable space are measurable.
  exact measurable_pi_apply (ULift.up n : ULift.{u} ℕ)

/-- The `n`th increment has exactly the prescribed sparse-jump law. -/
private theorem sparseIncrement_law (n : ℕ) :
    HasLaw (sparseIncrement.{u} n) (sparseJumpMarginal n) sparseJumpMeasure := by
  -- Proof comment: evaluation at `ULift.up n` is measure preserving for the infinite product law.
  exact (measurePreserving_eval_infinitePi sparseJumpFamily.{u} (ULift.up n)).hasLaw

/-- Each sparse increment is identically distributed with the identity
under its one-dimensional marginal law. -/
private theorem sparseIncrement_identDistrib (n : ℕ) :
    IdentDistrib (sparseIncrement n) id sparseJumpMeasure (sparseJumpMarginal n) := by
  refine ⟨(sparseIncrement_measurable n).aemeasurable, aemeasurable_id, ?_⟩
  simpa using (sparseIncrement_law n).map_eq

/-- The sparse increments are independent. -/
private theorem sparseIncrement_iIndepFun :
    iIndepFun sparseIncrement.{u} sparseJumpMeasure := by
  have hcoord :
      iIndepFun (fun i : ULift.{u} ℕ ↦ fun ω : Omega0.{u} ↦ ω i) sparseJumpMeasure := by
    simpa [sparseJumpMeasure] using
      (iIndepFun_infinitePi (P := sparseJumpFamily) (fun _ ↦ measurable_id) :
        iIndepFun (fun i (ω : Omega0) ↦ ω i) sparseJumpMeasure)
  -- Proof comment: restrict the independent coordinate family along the injective map `ULift.up`.
  exact hcoord.precomp (g := (ULift.up : ℕ → ULift.{u} ℕ)) ULift.up_injective

/-- Every sparse increment is square integrable. -/
private theorem sparseIncrement_memLp_two (n : ℕ) :
    MemLp (sparseIncrement n) 2 sparseJumpMeasure := by
  -- Proof comment: transport the one-dimensional `L²` statement through identical distribution.
  exact (sparseIncrement_identDistrib n).symm.memLp_snd (sparseJumpMarginal_memLp_two n)

/-- Every sparse increment is integrable. -/
private theorem sparseIncrement_integrable (n : ℕ) :
    Integrable (sparseIncrement n) sparseJumpMeasure := by
  -- Proof comment: `L²` integrability implies `L¹` integrability on a probability space.
  exact (sparseIncrement_memLp_two n).integrable (by norm_num)

/-- Every sparse increment has integrable square. -/
private theorem sparseIncrement_sqIntegrable (n : ℕ) :
    Integrable (fun ω ↦ (sparseIncrement n ω) ^ (2 : ℕ)) sparseJumpMeasure := by
  -- Proof comment: unwrap `MemLp` at exponent `2` into integrability of the square.
  exact (memLp_two_iff_integrable_sq
    ((sparseIncrement_measurable n).stronglyMeasurable.aestronglyMeasurable)).1
      (sparseIncrement_memLp_two n)

/-- The sparse increments are centered. -/
private theorem sparseIncrement_mean_zero (n : ℕ) :
    sparseJumpMeasure[sparseIncrement n] = 0 := by
  -- Proof comment: the pushforward law is centered, so the coordinate expectation is `0`.
  simpa [sparseJumpMarginal_mean_zero n] using (sparseIncrement_law n).integral_eq

/-- Every sparse increment has second moment `1`. -/
private theorem sparseIncrement_secondMoment (n : ℕ) :
    sparseJumpMeasure[fun ω ↦ (sparseIncrement n ω) ^ (2 : ℕ)] = 1 := by
  -- Proof comment: push the square through identical distribution and use the explicit marginal
  -- second moment.
  simpa [Function.comp, sparseJumpMarginal_secondMoment n] using
    ((sparseIncrement_identDistrib n).comp (by fun_prop :
      Measurable (fun x : ℝ ↦ x ^ (2 : ℕ)))).integral_eq

/-- The `L¹` norm of the `n`th sparse increment is exactly
`(1 / 2) ^ (n + 1)`. -/
private theorem sparseIncrement_eLpNorm_one (n : ℕ) :
    eLpNorm (sparseIncrement n) 1 sparseJumpMeasure = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  -- Proof comment: rewrite the `L¹` norm as the integral of the pointwise norm and evaluate that
  -- integral through the one-dimensional marginal law.
  calc
    eLpNorm (sparseIncrement n) 1 sparseJumpMeasure =
        ENNReal.ofReal (∫ ω, ‖sparseIncrement n ω‖ ∂sparseJumpMeasure) := by
          rw [eLpNorm_one_eq_lintegral_enorm]
          exact (ofReal_integral_norm_eq_lintegral_enorm (sparseIncrement_integrable n)).symm
    _ = ENNReal.ofReal (∫ x, ‖x‖ ∂sparseJumpMarginal n) := by
          refine congrArg ENNReal.ofReal ?_
          simpa [Function.comp] using
            ((sparseIncrement_identDistrib n).comp (by fun_prop :
              Measurable (fun x : ℝ ↦ ‖x‖))).integral_eq
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
          rw [sparseJumpMarginal_normMoment]

/-- The martingale itself is the partial-sum process of the sparse
increments. -/
private def sparsePartialSum : ℕ → Omega0 → ℝ :=
  partialSum sparseIncrement

/-- Every deterministic stage of the sparse partial sums is
measurable. -/
private theorem sparsePartialSum_measurable (n : ℕ) :
    Measurable (sparsePartialSum n) := by
  -- Proof comment: finite partial sums of measurable increments are measurable.
  simpa [sparsePartialSum] using
    partialSum_measurable sparseIncrement sparseIncrement_measurable n

/-- The natural filtration of the sparse partial sums. -/
private noncomputable def sparseFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Omega0) :=
  Filtration.natural sparsePartialSum
    (fun n ↦ (sparsePartialSum_measurable n).stronglyMeasurable)

/-- The sparse partial-sum process is a martingale for its natural
filtration. -/
private theorem sparsePartialSum_martingale :
    Martingale sparsePartialSum sparseFiltration sparseJumpMeasure := by
  -- The increments are measurable, integrable, centered, and independent.
  simpa [sparsePartialSum, sparseFiltration] using
    (ProbabilityTheory.martingale_partialSum_of_mean_zero
      sparseIncrement_measurable
      sparseIncrement_integrable sparseIncrement_mean_zero sparseIncrement_iIndepFun)

/-- Every deterministic stage of the sparse partial-sum process is in
`L²`. -/
private theorem sparsePartialSum_memLp_two (n : ℕ) :
    MemLp (sparsePartialSum n) 2 sparseJumpMeasure := by
  have hsq :
      Integrable (fun ω ↦ (sparsePartialSum n ω) ^ (2 : ℕ)) sparseJumpMeasure := by
    simpa [sparsePartialSum] using
      (ProbabilityTheory.integrable_sq_partialSum
        sparseIncrement_measurable sparseIncrement_sqIntegrable n)
  exact (memLp_two_iff_integrable_sq
    ((sparsePartialSum_measurable n).stronglyMeasurable.aestronglyMeasurable)).2 hsq

/-- The `L¹` norm of the sparse partial sums is dominated by the
corresponding finite geometric series. -/
private theorem sparsePartialSum_eLpNorm_one_le_geometricSum (n : ℕ) :
    eLpNorm (sparsePartialSum n) 1 sparseJumpMeasure ≤
      ENNReal.ofReal (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) := by
  induction n with
  | zero =>
      -- Proof comment: the empty partial sum is the zero process.
      have hzero : partialSum sparseIncrement 0 = (0 : Omega0 → ℝ) := by
        funext ω
        simp [partialSum]
      rw [sparsePartialSum, hzero, eLpNorm_zero]
      simp
  | succ n ih =>
      have hMeasSum :
          AEStronglyMeasurable (sparsePartialSum n) sparseJumpMeasure := by
        exact ((sparsePartialSum_measurable n).stronglyMeasurable).aestronglyMeasurable
      have hMeasInc :
          AEStronglyMeasurable (sparseIncrement n) sparseJumpMeasure := by
        exact ((sparseIncrement_measurable n).stronglyMeasurable).aestronglyMeasurable
      calc
        eLpNorm (sparsePartialSum (n + 1)) 1 sparseJumpMeasure =
            eLpNorm (fun ω ↦ sparsePartialSum n ω + sparseIncrement n ω) 1 sparseJumpMeasure := by
              refine eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
              simp [sparsePartialSum, partialSum, Finset.sum_range_succ]
        _ ≤ eLpNorm (sparsePartialSum n) 1 sparseJumpMeasure +
              eLpNorm (sparseIncrement n) 1 sparseJumpMeasure := by
              exact eLpNorm_add_le hMeasSum hMeasInc le_rfl
        _ ≤ ENNReal.ofReal (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) +
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
              exact add_le_add ih (by
                simpa using le_of_eq (sparseIncrement_eLpNorm_one n))
        _ = ENNReal.ofReal (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) := by
              rw [← ENNReal.ofReal_add]
              · simp [Finset.sum_range_succ, add_comm]
              · positivity
              · positivity

/-- The sparse partial sums are uniformly bounded in `L¹` by `1`. -/
private theorem sparsePartialSum_eLpNorm_one_le_one (n : ℕ) :
    eLpNorm (sparsePartialSum n) 1 sparseJumpMeasure ≤ 1 := by
  have hgeom :
      (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 := by
    calc
      (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [pow_succ', mul_comm]
      _ ≤ (1 / 2 : ℝ) * 2 := by
            gcongr
            exact sum_geometric_two_le n
      _ = 1 := by norm_num
  calc
    eLpNorm (sparsePartialSum n) 1 sparseJumpMeasure ≤
        ENNReal.ofReal (∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ (i + 1)) :=
      sparsePartialSum_eLpNorm_one_le_geometricSum n
    _ ≤ ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_le_ofReal hgeom
    _ = 1 := by norm_num

/-- The square variation of the sparse partial-sum martingale agrees
almost everywhere with the deterministic process `n ↦ n`. -/
private theorem sparsePartialSum_squareVariation_ae_eq_nat (n : ℕ) :
    ⟨sparsePartialSum⟩[sparseFiltration, sparseJumpMeasure] n =ᵐ[sparseJumpMeasure]
      fun _ ↦ (n : ℝ) := by
  -- The bracket is the deterministic sum of the second moments, all equal to `1`.
  simpa [sparsePartialSum, sparseFiltration, sparseIncrement_secondMoment] using
    (ProbabilityTheory.squareVariation_partialSum_ae_eq
      sparseIncrement_measurable sparseIncrement_sqIntegrable
      sparseIncrement_mean_zero sparseIncrement_iIndepFun n)

/-- There exists a real martingale on a filtered probability space that is square integrable at
each time and converges almost surely to its canonical limit process, while its canonical square
variation fails to be almost surely bounded above along sample paths. -/
public theorem exists_ae_limit_unbounded_bracket :
    ∃ (Ω : Type u) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ),
        Martingale X ℱ μ ∧
          (∀ n, MemLp (X n) 2 μ) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
          ¬ ∀ᵐ ω ∂μ, BddAbove (Set.range fun n ↦ ⟨X⟩[ℱ, μ] n ω) := by
  have hX : Martingale sparsePartialSum sparseFiltration sparseJumpMeasure :=
    sparsePartialSum_martingale
  have hX_memLp : ∀ n, MemLp (sparsePartialSum n) 2 sparseJumpMeasure :=
    sparsePartialSum_memLp_two
  have h_ae_tendsto :
      ∀ᵐ ω ∂sparseJumpMeasure,
        Tendsto (fun n ↦ sparsePartialSum n ω) atTop
          (𝓝 (sparseFiltration.limitProcess sparsePartialSum sparseJumpMeasure ω)) := by
    -- Proof comment: the martingale is uniformly `L¹`-bounded, so the canonical limit-process
    -- convergence theorem applies directly.
    exact hX.submartingale.ae_tendsto_limitProcess sparsePartialSum_eLpNorm_one_le_one
  have hSquareAll :
      ∀ᵐ ω ∂sparseJumpMeasure,
        ∀ n, ⟨sparsePartialSum⟩[sparseFiltration, sparseJumpMeasure] n ω = (n : ℝ) := by
    -- Proof comment: merge the timewise almost-everywhere bracket identities into one full-measure
    -- event before arguing pointwise.
    simpa [Filter.EventuallyEq] using
      (ae_all_iff.2 fun n ↦ sparsePartialSum_squareVariation_ae_eq_nat n)
  have hNotBdd :
      ¬ ∀ᵐ ω ∂sparseJumpMeasure,
        BddAbove (Set.range fun n ↦ ⟨sparsePartialSum⟩[sparseFiltration, sparseJumpMeasure] n ω) := by
    intro hBddAe
    have hnotFalseAe : ¬ ∀ᵐ ω ∂sparseJumpMeasure, False := by
      rw [ae_iff]
      simp
    have hFalseAe : ∀ᵐ ω ∂sparseJumpMeasure, False := by
      filter_upwards [hSquareAll, hBddAe] with ω hω hBdd
      have hNatBdd : BddAbove (Set.range fun n : ℕ ↦ (n : ℝ)) := by
        rcases hBdd with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro x ⟨n, rfl⟩
        simpa [hω n] using ha ⟨n, rfl⟩
      exact (Filter.not_bddAbove_of_tendsto_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))) hNatBdd
    exact hnotFalseAe hFalseAe
  exact ⟨Omega0, inferInstance, sparseJumpMeasure, inferInstance, sparseFiltration, sparsePartialSum,
    hX, hX_memLp, h_ae_tendsto, hNotBdd⟩

end

end MeasureTheory.Martingale
