/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.CentralLimit.Lindeberg
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import ReasLib.MeasureTheory.Measure.DiracConvergence

/-!
# Variance-weighted row measures

The measure of a row sums the laws of its entries weighted by the squares
of those entries. For centered normed arrays the measure has total mass
one. With independent entries and unit row-sum variance, its mass on
`{x | ε < |x|}` is the Lindeberg quantity at threshold `ε`.

The Lindeberg condition makes these tail masses vanish at every positive
threshold, giving weak convergence of the weighted row laws to the Dirac
law at zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 15.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω]

namespace RealRandomVariableArray

/-- The variance-weighted row measure `νₙ` obtained from the `n`-th row by summing the pushforwards
of the measures with density `Xₙ,ᵢ^2`. -/
@[expose] def varianceWeightedRowMeasure (A : RealRandomVariableArray Ω) (P : Measure Ω) (n : ℕ) :
    Measure ℝ :=
  ∑ i : Fin (A.rowLength n),
    (P.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)).map (A n i)

section

variable (A : RealRandomVariableArray Ω) (P : Measure Ω) [IsProbabilityMeasure P]
variable [A.IsNormed P]

-- Proof sketch: unfold `varianceWeightedRowMeasure`, evaluate the pushforward-with-density sum on
-- the Borel set `{x | ε < |x|}`, and rewrite each summand as the corresponding truncated second
-- moment.
/-- For a normed array over a probability measure, the real mass that `νₙ` assigns to
`{x | ε < |x|}` equals the sum of the entry second moments truncated to the corresponding events. -/
theorem varianceWeightedRowMeasure_tail_eq
    (ε : ℝ) (n : ℕ) :
    (A.varianceWeightedRowMeasure P n).real {x | ε < |x|} =
      ∑ i : Fin (A.rowLength n),
        ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂P := by
  classical
  let s : Set ℝ := {x | ε < |x|}
  have hs : MeasurableSet s := by
    -- Proof comment: the tail set is measurable because `x ↦ |x|` is measurable.
    exact measurableSet_lt measurable_const (continuous_id.abs.measurable)
  -- Proof comment: expand the finite weighted-row measure sum and compute each pushforward term on
  -- the tail set.
  rw [varianceWeightedRowMeasure, Measure.real_def, Measure.finsetSum_apply]
  have hFinite (i : Fin (A.rowLength n)) :
      ((P.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)).map (A n i)) s ≠ ⊤ := by
    rw [Measure.map_apply (A.measurable_entry n i) hs]
    have hSq : Integrable (fun ω ↦ (A n i ω) ^ 2) P :=
      (IsNormed.memLp_two (A := A) (μ := P) n i).integrable_sq
    have hDensityFinite := isFiniteMeasure_withDensity_ofReal hSq.hasFiniteIntegral
    exact ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt hDensityFinite.measure_univ_lt_top)
  rw [ENNReal.toReal_sum (fun i _ ↦ hFinite i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs_pre : MeasurableSet ((A n i) ⁻¹' s) :=
    (A.measurable_entry n i) hs
  have hDensity_meas :
      AEMeasurable (fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)) (P.restrict ((A n i) ⁻¹' s)) := by
    exact (((A.measurable_entry n i).pow_const 2).ennreal_ofReal.aemeasurable).restrict
  have hDensity_lt_top :
      ∀ᵐ ω ∂(P.restrict ((A n i) ⁻¹' s)), ENNReal.ofReal ((A n i ω) ^ 2) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ by simp
  calc
    ((((P.withDensity fun ω ↦ ENNReal.ofReal ((A n i ω) ^ 2)).map (A n i)) s).toReal) =
        (∫⁻ ω in (A n i) ⁻¹' s, ENNReal.ofReal ((A n i ω) ^ 2) ∂P).toReal := by
          rw [Measure.map_apply (A.measurable_entry n i) hs, withDensity_apply _ hs_pre]
    _ = ∫ ω in (A n i) ⁻¹' s, (A n i ω) ^ 2 ∂P := by
          -- Proof comment: the density is finite everywhere, so `integral_toReal` converts the
          -- lower integral over the restricted measure into the corresponding set integral.
          simpa [ENNReal.toReal_ofReal, sq_nonneg] using
            (MeasureTheory.integral_toReal (μ := P.restrict ((A n i) ⁻¹' s))
              hDensity_meas hDensity_lt_top).symm
    _ = ∫ ω, Set.indicator ((A n i) ⁻¹' s) (fun ω ↦ (A n i ω) ^ 2) ω ∂P := by
          rw [MeasureTheory.integral_indicator hs_pre]
    _ = ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂P := by
          simp [s]

end

section

variable (A : RealRandomVariableArray Ω) (P : Measure Ω) [IsProbabilityMeasure P]
variable [hCentered : A.IsCentered P] [A.IsNormed P]

/-- For a centered, normed array, the real mass of the whole weighted row measure is one. -/
private lemma varianceWeightedRowMeasure_real_univ
    (n : ℕ) :
    (A.varianceWeightedRowMeasure P n).real Set.univ = 1 := by
  have hTail :=
    varianceWeightedRowMeasure_tail_eq (A := A) (P := P) (-1) n
  have hUniv : {x : ℝ | (-1 : ℝ) < |x|} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    linarith [abs_nonneg x]
  rw [hUniv] at hTail
  -- Proof comment: evaluating the tail identity at `ε = -1` turns the tail set into all of
  -- `ℝ`, so the total mass becomes the sum of the entry second moments.
  calc
    (A.varianceWeightedRowMeasure P n).real Set.univ =
        ∑ i : Fin (A.rowLength n),
          ∫ ω, Set.indicator {ω | (-1 : ℝ) < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂P := by
          simpa [hUniv] using hTail
    _ = ∑ i : Fin (A.rowLength n), ∫ ω, (A n i ω) ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hAll : {ω : Ω | (-1 : ℝ) < |A n i ω|} = Set.univ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            linarith [abs_nonneg (A n i ω)]
          simp [hAll]
    _ = ∑ i : Fin (A.rowLength n), Var[A n i; P] := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact
            (ProbabilityTheory.variance_of_integral_eq_zero
              (A.measurable_entry n i).aemeasurable
              (RealRandomVariableArray.IsCentered.expectation_eq_zero
                (A := A) (μ := P) n i)).symm
    _ = 1 := RealRandomVariableArray.IsNormed.variance_sum_eq_one (A := A) (μ := P) n

-- Proof sketch: evaluate `varianceWeightedRowMeasure A P n` on `Set.univ`, rewrite each summand
-- as the second moment of `A.entry n i`, use centering to identify it with the variance, and then
-- apply the row-normalization hypothesis.
/-- The variance-weighted row measure has total mass `1` under the centered and normed
hypotheses. -/
instance isProbabilityMeasure_varianceWeightedRowMeasure
    (n : ℕ) :
    IsProbabilityMeasure (A.varianceWeightedRowMeasure P n) := by
  -- Proof comment: `real Set.univ = 1` is the canonical criterion for being a probability
  -- measure.
  rw [MeasureTheory.isProbabilityMeasure_iff_real]
  exact varianceWeightedRowMeasure_real_univ (A := A) (P := P) n

/-- For a centered, normed array, the probability law `νₙ` is obtained by summing the
entry laws in row `n` weighted by `x^2`. -/
@[expose] def varianceWeightedRowLaw (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨A.varianceWeightedRowMeasure P n,
    isProbabilityMeasure_varianceWeightedRowMeasure (hCentered := hCentered) A P n⟩

/-- Coercing the weighted row probability law to a measure gives the sum of the
square-weighted entry laws. -/
@[simp] theorem varianceWeightedRowLaw_toMeasure (n : ℕ) :
    (A.varianceWeightedRowLaw P n : Measure ℝ) = A.varianceWeightedRowMeasure P n := rfl

end

section

variable (A : RealRandomVariableArray Ω) (P : Measure Ω) [IsProbabilityMeasure P]
variable [A.IsIndependent P] [A.IsNormed P]

/-- For an independent, centered, normed array, every row sum has variance one. -/
private lemma variance_rowSum_eq_one [A.IsCentered P]
    (n : ℕ) :
    Var[A.rowSum n; P] = 1 := by
  have hPairwise : Pairwise fun i j : Fin (A.rowLength n) ↦ A n i ⟂ᵢ[P] A n j := by
    intro i j hij
    exact (RealRandomVariableArray.IsIndependent.rowwise (A := A) (μ := P) n).indepFun hij
  -- Proof comment: rowwise independence identifies the row-sum variance with the sum of the entry
  -- variances, and the normed-array hypothesis normalizes that sum to `1`.
  calc
    Var[A.rowSum n; P] = ∑ i : Fin (A.rowLength n), Var[A n i; P] := by
      simpa [RealRandomVariableArray.rowSum] using
        ProbabilityTheory.IndepFun.variance_sum
          (μ := P) (X := fun i : Fin (A.rowLength n) ↦ A n i) (s := Finset.univ)
          (hs := fun i _ ↦ RealRandomVariableArray.IsNormed.memLp_two (A := A) (μ := P) n i)
          (by
            intro i _ j _ hij
            exact hPairwise hij)
    _ = 1 := RealRandomVariableArray.IsNormed.variance_sum_eq_one (A := A) (μ := P) n

section

variable [hCentered : A.IsCentered P]

/-- With unit row-sum variance, the Lindeberg quantity at a positive threshold `ε` is
the sum of second moments truncated to the events `{ω | ε < |A n i ω|}`. -/
private lemma lindebergFunction_eq_truncatedMoment
    {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    A.lindebergFunction P ε n =
      ∑ i : Fin (A.rowLength n),
        ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂P := by
  -- Proof comment: normalize `Var[A.rowSum n; P]` to `1` and rewrite `ε^2 < X^2` as
  -- `ε < |X|` because `ε > 0`.
  rw [RealRandomVariableArray.lindebergFunction_def]
  rw [variance_rowSum_eq_one (A := A) (P := P) n, inv_one, one_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs :
      {ω | ε ^ 2 * (1 : ℝ) < (A n i ω) ^ 2} = {ω | ε < |A n i ω|} := by
    ext ω
    simp [sq_lt_sq, abs_of_pos hε]
  rw [hs]

end

end

/-- For an independent, centered, normed array, the Lindeberg condition is equivalent
to the row sums of second moments truncated to `{ω | ε < |A n i ω|}` tending to zero for
every positive threshold `ε`. -/
theorem satisfiesLindebergCondition_iff (A : RealRandomVariableArray Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] [A.IsIndependent μ] [hCentered : A.IsCentered μ] [A.IsNormed μ] :
    A.SatisfiesLindebergCondition μ ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε →
        Tendsto
          (fun n ↦
            ∑ i : Fin (A.rowLength n),
              ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂μ)
          atTop (𝓝 0) := by
  constructor
  · intro hLindeberg ε hε
    -- Proof comment: rewrite the defining Lindeberg quantity into the textbook truncated
    -- second-moment expression row by row.
    simpa [lindebergFunction_eq_truncatedMoment (A := A) (P := μ) hε] using
      hLindeberg.lindeberg_tendsto hε
  · intro hTrunc
    -- Proof comment: package the same rowwise rewrite back into the structure fields of
    -- `SatisfiesLindebergCondition`.
    refine
      { toIsCentered := hCentered
        memLp_two := RealRandomVariableArray.IsNormed.memLp_two (A := A) (μ := μ)
        lindeberg_tendsto := ?_ }
    intro ε hε
    simpa [lindebergFunction_eq_truncatedMoment (A := A) (P := μ) hε] using hTrunc hε

section

variable (A : RealRandomVariableArray Ω) (P : Measure Ω) [IsProbabilityMeasure P]
variable [A.IsIndependent P] [A.IsNormed P]

/-- Under the Lindeberg condition, the weighted row laws of an independent, normed array
have masses tending to zero on every strict tail `{x | ε < |x|}` with `ε > 0`. -/
private lemma weightedRowLaw_tail_tendsto_zero
    (hLindeberg : A.SatisfiesLindebergCondition P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (A.varianceWeightedRowLaw P (hCentered := hLindeberg.toIsCentered) n :
        Measure ℝ).real {x | ε < |x|})
      atTop (𝓝 0) := by
  -- The strict tail identity identifies the weighted masses with the truncated second moments.
  have hEq :
      (fun n ↦ (A.varianceWeightedRowLaw P (hCentered := hLindeberg.toIsCentered) n :
        Measure ℝ).real {x | ε < |x|}) =
        (fun n ↦
          ∑ i : Fin (A.rowLength n),
            ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂P) := by
    funext n
    simpa only [varianceWeightedRowLaw_toMeasure] using A.varianceWeightedRowMeasure_tail_eq P ε n
  rw [hEq]
  exact ((satisfiesLindebergCondition_iff (A := A) (μ := P)
    (hCentered := hLindeberg.toIsCentered)).mp hLindeberg) hε

-- The strict tails are the truncated second-moment sums. Independence and normalization give
-- unit row-sum variance, and the Lindeberg condition supplies centering and makes the tails tend
-- to zero.
/-- If an independent, normed real random-variable array satisfies the Lindeberg condition,
its variance-weighted row laws converge weakly to the Dirac probability at zero. -/
theorem tendsto_varianceWeightedRowLaw
    (h_lindeberg : A.SatisfiesLindebergCondition P) :
    Tendsto (fun n ↦ A.varianceWeightedRowLaw P (hCentered := h_lindeberg.toIsCentered) n)
      atTop (𝓝 (diracProba (0 : ℝ))) := by
  refine ProbabilityMeasure.tendsto_diracProba_zero_of_tail ?_
  intro ε hε
  exact weightedRowLaw_tail_tendsto_zero A P h_lindeberg hε

end

end RealRandomVariableArray
