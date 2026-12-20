/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import ReasLib.Probability.Process.PartialSum

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Probability.CentralLimit.LindebergFeller
import ReasLib.Probability.ConvergenceInDistribution
import ReasLib.Probability.Process.PartialSum.Filtration
import ReasLib.Probability.Series.Independent

/-!
# Almost-sure convergence of bounded independent series

For independent, measurable, uniformly bounded real random variables, summable
variances imply almost-sure convergence of the centered partial sums. The original
partial sums also converge almost surely when the partial sums of the expectations
converge. Conversely, almost-sure convergence of the original partial sums implies
summable variances, via a Lindeberg central limit argument for normalized tails.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory

universe u

noncomputable section

variable {Ω : Type u} [MeasurableSpace Ω]

/-- An independent, measurable, uniformly bounded real sequence has almost-surely
convergent centered partial sums once its variances are summable. -/
theorem ae_tendsto_centeredPartialSum_of_summable_variance
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P)
    (hY_bound : ∀ n ω, |Y n ω| ≤ B)
    (hVar : Summable (fun n : ℕ ↦ Var[Y n; P])) :
    ∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto
        (fun n ↦ partialSum (fun k ω ↦ Y k ω - P[Y k]) n ω)
        atTop (𝓝 s) := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ Y n ω - P[Y n]
  have hY_memLp : ∀ n, MemLp (Y n) 2 P := by
    intro n
    -- the finite probability measure turns the uniform bound into an `L²` bound.
    refine MemLp.of_bound (p := (2 : ENNReal)) (hY_meas n).aestronglyMeasurable |B| ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using le_trans (hY_bound n ω) (le_abs_self B)
  have hZ_memLp : ∀ n, MemLp (Z n) 2 P := by
    intro n
    -- subtracting the deterministic mean preserves `L²` membership.
    exact (hY_memLp n).sub (memLp_const (P[Y n]))
  have hZ_centered : ∀ n, P[Z n] = 0 := by
    intro n
    have hY_int : Integrable (Y n) P := (hY_memLp n).integrable one_le_two
    -- the centered variable is `Yₙ - E[Yₙ]`, so its expectation vanishes.
    change ∫ ω, (Y n ω - P[Y n]) ∂P = 0
    rw [integral_sub hY_int (integrable_const _)]
    simp
  have hZ_indep : iIndepFun Z P := by
    -- centering each coordinate is a measurable coordinatewise transform.
    exact hY_indep.comp (fun n x ↦ x - P[Y n]) (fun _ ↦ measurable_id.sub measurable_const)
  have hZ_var : Summable (fun n : ℕ ↦ Var[Z n; P]) := by
    -- translating by a constant does not change variance.
    refine hVar.congr ?_
    intro n
    symm
    simpa [Z] using
      ProbabilityTheory.variance_sub_const
        (μ := P) (X := Y n) ((hY_meas n).aestronglyMeasurable) (P[Y n])
  rcases exists_measurable_ae_tendsto_partialSum_of_summable_variance P Z hZ_indep hZ_memLp
      hZ_centered hZ_var with ⟨Zlim, _, hZlim⟩
  filter_upwards [hZlim] with ω hω
  exact ⟨Zlim ω, hω⟩

/-- An independent, measurable, uniformly bounded real sequence has almost-surely
convergent partial sums once its expectation partial sums converge and its variances are summable. -/
theorem ae_tendsto_partialSum_of_tendsto_mean_and_summable_variance
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P)
    (hY_bound : ∀ n ω, |Y n ω| ≤ B)
    (hExp :
      ∃ s : ℝ,
        Tendsto
          (fun n : ℕ ↦ Finset.sum (Finset.range n) fun k ↦ P[Y k])
          atTop (𝓝 s))
    (hVar : Summable (fun n : ℕ ↦ Var[Y n; P])) :
    ∀ᵐ ω ∂P, ∃ s : ℝ,
      Tendsto
        (fun n ↦ partialSum Y n ω)
        atTop (𝓝 s) := by
  rcases hExp with ⟨sExp, hsExp⟩
  have hCentered :
      ∀ᵐ ω ∂P, ∃ s : ℝ,
        Tendsto
          (fun n ↦ partialSum (fun k ω ↦ Y k ω - P[Y k]) n ω)
          atTop (𝓝 s) :=
    ae_tendsto_centeredPartialSum_of_summable_variance P Y B hY_meas hY_indep hY_bound hVar
  filter_upwards [hCentered] with ω hω
  rcases hω with ⟨sCentered, hsCentered⟩
  refine ⟨sCentered + sExp, ?_⟩
  have hsum_eq :
      ∀ n : ℕ,
        Finset.sum (Finset.range n) (fun k ↦ Y k ω) =
          Finset.sum (Finset.range n) (fun k ↦ (Y k ω - P[Y k])) +
            Finset.sum (Finset.range n) (fun k ↦ P[Y k]) := by
    intro n
    -- decompose each partial sum into its centered part plus the mean correction.
    calc
      Finset.sum (Finset.range n) (fun k ↦ Y k ω)
          = Finset.sum (Finset.range n) (fun k ↦ (Y k ω - P[Y k]) + P[Y k]) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              ring
      _ = Finset.sum (Finset.range n) (fun k ↦ (Y k ω - P[Y k])) +
            Finset.sum (Finset.range n) (fun k ↦ P[Y k]) := by
              rw [Finset.sum_add_distrib]
  have hsum_eventually :
      (fun n : ℕ ↦ Finset.sum (Finset.range n) (fun k ↦ Y k ω)) =ᶠ[atTop]
        fun n ↦
          Finset.sum (Finset.range n) (fun k ↦ (Y k ω - P[Y k])) +
            Finset.sum (Finset.range n) (fun k ↦ P[Y k]) :=
    Filter.Eventually.of_forall hsum_eq
  refine (tendsto_congr' hsum_eventually).2 ?_
  -- add the deterministic mean partial sums back to the centered convergence.
  exact hsCentered.add hsExp

/-- If the variance series is not summable, then some variance term is
strictly positive. -/
private lemma exists_variance_pos_of_not_summable
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ)
    (hVar_notSummable : ¬ Summable (fun n : ℕ ↦ Var[Y n; P])) :
    ∃ N0 : ℕ, 0 < Var[Y N0; P] := by
  by_contra hNone
  have hZero : ∀ n : ℕ, Var[Y n; P] = 0 := by
    intro n
    have hEq : ¬ 0 < Var[Y n; P] := by
      exact fun hpos ↦ hNone ⟨n, hpos⟩
    exact le_antisymm (le_of_not_gt hEq) (ProbabilityTheory.variance_nonneg (Y n) P)
  exact hVar_notSummable <| by simp [hZero]

/-- The square root of the cumulative variance from coordinate `N0` through `N0 + n`. -/
private def tailVarianceNormalizer
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N0 : ℕ) : ℕ → ℝ :=
  fun n ↦ Real.sqrt (Finset.sum (Finset.range (n + 1)) fun k ↦ Var[Y (N0 + k); P])

/-- When the initial tail variance is positive, every cumulative tail
normalizer is positive. -/
private lemma tailVarianceNormalizer_pos
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) {N0 : ℕ}
    (hVar0 : 0 < Var[Y N0; P]) :
    ∀ n : ℕ, 0 < tailVarianceNormalizer P Y N0 n := by
  intro n
  have hsum_pos :
      0 < Finset.sum (Finset.range (n + 1)) (fun k ↦ Var[Y (N0 + k); P]) := by
    have hterm_nonneg :
        ∀ k : ℕ, 0 ≤ Var[Y (N0 + k); P] := by
      intro k
      exact ProbabilityTheory.variance_nonneg (Y (N0 + k)) P
    have hle :
        Var[Y N0; P] ≤ Finset.sum (Finset.range (n + 1)) (fun k ↦ Var[Y (N0 + k); P]) := by
      have hmem : 0 ∈ Finset.range (n + 1) := by simp
      simpa using
        (Finset.single_le_sum
          (f := fun k : ℕ ↦ Var[Y (N0 + k); P])
          (s := Finset.range (n + 1))
          (fun k hk ↦ hterm_nonneg k) hmem)
    exact lt_of_lt_of_le hVar0 hle
  -- the square root preserves positivity on the cumulative positive variance sum.
  exact Real.sqrt_pos.2 hsum_pos

/-- Non-summability of the shifted tail variances makes the tail
normalizer tend to `+∞`. -/
private lemma tailVarianceNormalizer_tendsto_atTop
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N0 : ℕ)
    (hTail_notSummable : ¬ Summable (fun n : ℕ ↦ Var[Y (N0 + n); P])) :
    Tendsto (tailVarianceNormalizer P Y N0) atTop atTop := by
  have hsum :
      Tendsto
        (fun n : ℕ ↦ Finset.sum (Finset.range n) fun k ↦ Var[Y (N0 + k); P])
        atTop atTop := by
    rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg]
    · exact hTail_notSummable
    · intro n
      exact ProbabilityTheory.variance_nonneg (Y (N0 + n)) P
  have hsum_shift :
      Tendsto
        (fun n : ℕ ↦ Finset.sum (Finset.range (n + 1)) fun k ↦ Var[Y (N0 + k); P])
        atTop atTop := by
    exact hsum.comp (tendsto_add_atTop_nat 1)
  -- the normalizer is the square root of the divergent cumulative tail variance.
  exact Real.tendsto_sqrt_atTop.comp hsum_shift

/-- On a probability space, the absolute expectation of a uniformly bounded real random
variable is bounded by the absolute value of the bound. -/
private lemma abs_expectation_le_absBound
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ)
    (hY_bound : ∀ n ω, |Y n ω| ≤ B) :
    ∀ n : ℕ, |P[Y n]| ≤ |B| := by
  intro n
  have hbound :
      ∀ᵐ ω ∂P, ‖Y n ω‖ ≤ |B| := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simpa [Real.norm_eq_abs] using le_trans (hY_bound n ω) (le_abs_self B)
  -- on a probability space, the integral norm is controlled by the uniform bound.
  calc
    |P[Y n]| = ‖∫ ω, Y n ω ∂P‖ := by simp [Real.norm_eq_abs]
    _ ≤ |B| * P.real Set.univ := by
          exact MeasureTheory.norm_integral_le_of_norm_le_const hbound
    _ = |B| := by simp

/-- After centering, uniformly bounded entries are bounded in absolute value
by `2 * |B|`. -/
private lemma abs_centered_le_two_mul_absBound
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ)
    (hY_bound : ∀ n ω, |Y n ω| ≤ B) :
    ∀ n ω, |Y n ω - P[Y n]| ≤ 2 * |B| := by
  intro n ω
  have hExp : |P[Y n]| ≤ |B| := abs_expectation_le_absBound P Y B hY_bound n
  -- the centered term splits into the sample value plus the deterministic mean.
  calc
    |Y n ω - P[Y n]| ≤ |Y n ω| + |P[Y n]| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (Y n ω) (-P[Y n])
    _ ≤ |B| + |B| := by
          exact add_le_add
            (le_trans (hY_bound n ω) (le_abs_self B))
            hExp
    _ = 2 * |B| := by ring

/-- The normalized centered tail entry is measurable in every row. -/
private lemma tailStandardizedCenteredArray_measurable_entry
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n))
    (n : ℕ) (i : Fin (n + 1)) :
    Measurable
      (fun ω ↦
        (tailVarianceNormalizer P Y N0 n)⁻¹ *
          (Y (N0 + i.1) ω - P[Y (N0 + i.1)])) := by
  -- each entry is a fixed scalar multiple of a measurable centered coordinate.
  simpa using ((hY_meas (N0 + i.1)).sub measurable_const).const_mul
    ((tailVarianceNormalizer P Y N0 n)⁻¹)

/-- The centered normalized tail variables packaged as a triangular
array. -/
private def tailStandardizedCenteredArray
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n)) :
    RealRandomVariableArray Ω :=
  RealRandomVariableArray.mk (fun n ↦ n + 1)
    (fun n i ω ↦
      (tailVarianceNormalizer P Y N0 n)⁻¹ * (Y (N0 + i.1) ω - P[Y (N0 + i.1)]))
    (tailStandardizedCenteredArray_measurable_entry P Y N0 hY_meas)

/-- The `n`-th row sum of the standardized tail array is the normalized
centered tail partial sum. -/
private lemma tailStandardizedCenteredArray_rowSum_eq
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n))
    (n : ℕ) (ω : Ω) :
    (tailStandardizedCenteredArray P Y N0 hY_meas).rowSum n ω =
      (tailVarianceNormalizer P Y N0 n)⁻¹ *
        Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω - P[Y (N0 + k)]) := by
  -- unfold the row sum and rewrite the `Fin (n + 1)` index as `range (n + 1)`.
  calc
    (tailStandardizedCenteredArray P Y N0 hY_meas).rowSum n ω
        = (∑ i : Fin (n + 1),
            (tailVarianceNormalizer P Y N0 n)⁻¹ *
              (Y (N0 + i.1) ω - P[Y (N0 + i.1)])) := by
            rw [RealRandomVariableArray.rowSum_apply]
            rfl
    _ = Finset.sum (Finset.range (n + 1)) (fun k ↦
          (tailVarianceNormalizer P Y N0 n)⁻¹ *
            (Y (N0 + k) ω - P[Y (N0 + k)])) := by
          simpa using
            (Fin.sum_univ_eq_sum_range
              (fun k : ℕ ↦
                (tailVarianceNormalizer P Y N0 n)⁻¹ *
                  (Y (N0 + k) ω - P[Y (N0 + k)]))
              (n + 1))
    _ = (tailVarianceNormalizer P Y N0 n)⁻¹ *
          Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω - P[Y (N0 + k)]) := by
            symm
            rw [Finset.mul_sum]

/-- Each entry in the normalized centered tail array is bounded by
`2 * |B|` divided by the square root of the cumulative tail variance for that row. -/
private lemma tailStandardizedCenteredArray_abs_le
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_bound : ∀ n ω, |Y n ω| ≤ B)
    (hVar0 : 0 < Var[Y N0; P])
    (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    |tailStandardizedCenteredArray P Y N0 hY_meas n i ω| ≤
      (tailVarianceNormalizer P Y N0 n)⁻¹ * (2 * |B|) := by
  have hσ_pos : 0 < tailVarianceNormalizer P Y N0 n :=
    tailVarianceNormalizer_pos P Y hVar0 n
  have hcentered :
      |Y (N0 + i.1) ω - P[Y (N0 + i.1)]| ≤ 2 * |B| :=
    abs_centered_le_two_mul_absBound P Y B hY_bound (N0 + i.1) ω
  -- positivity of the row normalizer lets the absolute value pass through the scalar.
  calc
    |tailStandardizedCenteredArray P Y N0 hY_meas n i ω|
        = (tailVarianceNormalizer P Y N0 n)⁻¹ *
            |Y (N0 + i.1) ω - P[Y (N0 + i.1)]| := by
              change |(tailVarianceNormalizer P Y N0 n)⁻¹ *
                (Y (N0 + i.1) ω - P[Y (N0 + i.1)])| = _
              rw [abs_mul, abs_of_pos (inv_pos.mpr hσ_pos)]
    _ ≤ (tailVarianceNormalizer P Y N0 n)⁻¹ * (2 * |B|) := by
          exact mul_le_mul_of_nonneg_left hcentered (by positivity)

/-- Every row of the standardized centered tail array is an independent
finite family. -/
private lemma tailStandardizedCenteredArray_isIndependent
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P) :
    (tailStandardizedCenteredArray P Y N0 hY_meas).IsIndependent P := by
  refine ⟨fun n ↦ ?_⟩
  have hshift_inj : Function.Injective (fun i : Fin (n + 1) ↦ N0 + i.1) := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_left_cancel hij
  let hrow : iIndepFun (fun i : Fin (n + 1) ↦ Y (N0 + i.1)) P :=
    hY_indep.precomp hshift_inj
  let g : Fin (n + 1) → ℝ → ℝ :=
    fun i x ↦ (tailVarianceNormalizer P Y N0 n)⁻¹ * (x - P[Y (N0 + i.1)])
  have hg : ∀ i, Measurable (g i) := by
    intro i
    simpa [g] using (measurable_id.sub measurable_const).const_mul
      ((tailVarianceNormalizer P Y N0 n)⁻¹)
  -- row independence is preserved under measurable coordinatewise centering and scaling.
  exact hrow.comp g hg

/-- The standardized centered tail array is centered entrywise. -/
private lemma tailStandardizedCenteredArray_isCentered
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_bound : ∀ n ω, |Y n ω| ≤ B) :
    (tailStandardizedCenteredArray P Y N0 hY_meas).IsCentered P := by
  refine ⟨fun n i ↦ ?_⟩
  have hYi_memLp : MemLp (Y (N0 + i.1)) 2 P := by
    -- the finite probability measure turns the uniform bound into an `L²` bound.
    refine MemLp.of_bound
      (p := (2 : ENNReal))
      (hY_meas (N0 + i.1)).aestronglyMeasurable
      |B| ?_
    exact Filter.Eventually.of_forall fun ω ↦ by
      simpa [Real.norm_eq_abs] using
        le_trans (hY_bound (N0 + i.1) ω) (le_abs_self B)
  have hcentered_memLp :
      MemLp (fun ω ↦ Y (N0 + i.1) ω - P[Y (N0 + i.1)]) 2 P :=
    hYi_memLp.sub (memLp_const (P[Y (N0 + i.1)]))
  have hmean_zero :
      P[fun ω ↦ Y (N0 + i.1) ω - P[Y (N0 + i.1)]] = 0 := by
    have hYi_int : Integrable (Y (N0 + i.1)) P := hYi_memLp.integrable one_le_two
    -- subtracting the deterministic expectation centers the variable exactly.
    change ∫ ω, (Y (N0 + i.1) ω - P[Y (N0 + i.1)]) ∂P = 0
    rw [integral_sub hYi_int (integrable_const _)]
    simp
  refine ⟨?_, ?_⟩
  · change Integrable (fun ω ↦ (tailVarianceNormalizer P Y N0 n)⁻¹ *
      (Y (N0 + i.1) ω - P[Y (N0 + i.1)])) P
    exact (hcentered_memLp.const_mul ((tailVarianceNormalizer P Y N0 n)⁻¹)).integrable one_le_two
  · -- a scalar multiple of a centered variable remains centered.
    change
      ∫ ω,
        (tailVarianceNormalizer P Y N0 n)⁻¹ *
          (Y (N0 + i.1) ω - P[Y (N0 + i.1)]) ∂P = 0
    rw [integral_const_mul]
    simp [hmean_zero]

/-- With positive initial tail variance, the square-integrable entries of each standardized
centered tail row have variances that sum to one. -/
private lemma tailStandardizedCenteredArray_isNormed
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_bound : ∀ n ω, |Y n ω| ≤ B)
    (hVar0 : 0 < Var[Y N0; P]) :
    (tailStandardizedCenteredArray P Y N0 hY_meas).IsNormed P := by
  refine ⟨?_, ?_⟩
  · intro n i
    have hYi_memLp : MemLp (Y (N0 + i.1)) 2 P := by
      -- the bounded tail coordinates stay square-integrable.
      refine MemLp.of_bound
        (p := (2 : ENNReal))
        (hY_meas (N0 + i.1)).aestronglyMeasurable
        |B| ?_
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using
          le_trans (hY_bound (N0 + i.1) ω) (le_abs_self B)
    have hcentered_memLp :
        MemLp (fun ω ↦ Y (N0 + i.1) ω - P[Y (N0 + i.1)]) 2 P :=
      hYi_memLp.sub (memLp_const (P[Y (N0 + i.1)]))
    change MemLp (fun ω ↦ (tailVarianceNormalizer P Y N0 n)⁻¹ *
      (Y (N0 + i.1) ω - P[Y (N0 + i.1)])) 2 P
    exact hcentered_memLp.const_mul ((tailVarianceNormalizer P Y N0 n)⁻¹)
  · intro n
    have hσ_pos : 0 < tailVarianceNormalizer P Y N0 n :=
      tailVarianceNormalizer_pos P Y hVar0 n
    have hσ_sq :
        (tailVarianceNormalizer P Y N0 n) ^ 2 =
          Finset.sum (Finset.range (n + 1)) (fun k ↦ Var[Y (N0 + k); P]) := by
      -- the normalizer squares back to the cumulative tail variance by definition.
      rw [tailVarianceNormalizer]
      rw [Real.sq_sqrt]
      exact Finset.sum_nonneg fun k hk ↦ ProbabilityTheory.variance_nonneg (Y (N0 + k)) P
    calc
      ∑ i : Fin ((tailStandardizedCenteredArray P Y N0 hY_meas).rowLength n),
          Var[tailStandardizedCenteredArray P Y N0 hY_meas n i; P]
        = ∑ i : Fin (n + 1),
            Var[Y (N0 + i.1); P] * (tailVarianceNormalizer P Y N0 n)⁻¹ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              calc
                Var[tailStandardizedCenteredArray P Y N0 hY_meas n i; P]
                    = Var[fun ω ↦ (Y (N0 + i.1) ω - P[Y (N0 + i.1)]) *
                        (tailVarianceNormalizer P Y N0 n)⁻¹; P] := by
                          have hentry :
                              tailStandardizedCenteredArray P Y N0 hY_meas n i =
                                fun ω ↦ (Y (N0 + i.1) ω - P[Y (N0 + i.1)]) *
                                  (tailVarianceNormalizer P Y N0 n)⁻¹ := by
                            funext ω
                            change (tailVarianceNormalizer P Y N0 n)⁻¹ *
                              (Y (N0 + i.1) ω - P[Y (N0 + i.1)]) = _
                            exact mul_comm _ _
                          rw [hentry]
                _ = Var[fun ω ↦ Y (N0 + i.1) ω - P[Y (N0 + i.1)]; P] *
                      (tailVarianceNormalizer P Y N0 n)⁻¹ ^ 2 := by
                        rw [variance_mul_const]
                _ = Var[Y (N0 + i.1); P] * (tailVarianceNormalizer P Y N0 n)⁻¹ ^ 2 := by
                      rw [variance_sub_const ((hY_meas (N0 + i.1)).aestronglyMeasurable)]
      _ = (∑ i : Fin (n + 1), Var[Y (N0 + i.1); P]) *
            (tailVarianceNormalizer P Y N0 n)⁻¹ ^ 2 := by
            rw [Finset.sum_mul]
      _ = 1 := by
            have hsum_fin :
                (∑ i : Fin (n + 1), Var[Y (N0 + i.1); P]) =
                  Finset.sum (Finset.range (n + 1)) (fun k ↦ Var[Y (N0 + k); P]) := by
              simpa using
                (Fin.sum_univ_eq_sum_range
                  (fun k : ℕ ↦ Var[Y (N0 + k); P])
                  (n + 1))
            have hσ_ne : tailVarianceNormalizer P Y N0 n ≠ 0 := ne_of_gt hσ_pos
            rw [hsum_fin, ← hσ_sq]
            field_simp [hσ_ne]

/-- The bounded normalized centered tail array satisfies the Lindeberg
condition. -/
private lemma tailStandardizedCenteredArray_satisfiesLindeberg
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ) (N0 : ℕ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P)
    (hY_bound : ∀ n ω, |Y n ω| ≤ B)
    (hVar0 : 0 < Var[Y N0; P])
    (hTail_notSummable : ¬ Summable (fun n : ℕ ↦ Var[Y (N0 + n); P])) :
    (tailStandardizedCenteredArray P Y N0 hY_meas).SatisfiesLindebergCondition P := by
  let A := tailStandardizedCenteredArray P Y N0 hY_meas
  have hA_indep : A.IsIndependent P :=
    tailStandardizedCenteredArray_isIndependent P Y N0 hY_meas hY_indep
  have hA_centered : A.IsCentered P :=
    tailStandardizedCenteredArray_isCentered P Y B N0 hY_meas hY_bound
  have hA_normed : A.IsNormed P :=
    tailStandardizedCenteredArray_isNormed P Y B N0 hY_meas hY_bound hVar0
  refine (@RealRandomVariableArray.satisfiesLindebergCondition_iff _ _ A P _
    hA_indep hA_centered hA_normed).2 ?_
  intro ε hε
  have hσ_tendsto :
      Tendsto (tailVarianceNormalizer P Y N0) atTop atTop :=
    tailVarianceNormalizer_tendsto_atTop P Y N0 hTail_notSummable
  have hscaled_zero :
      Tendsto
        (fun n : ℕ ↦ (tailVarianceNormalizer P Y N0 n)⁻¹ * (2 * |B|))
        atTop (𝓝 0) := by
    -- the deterministic rowwise entry bound shrinks to `0` because `σₙ → ∞`.
    simpa [mul_comm] using
      (tendsto_inv_atTop_zero.comp hσ_tendsto).mul_const (2 * |B|)
  have hsmall :
      ∀ᶠ n in atTop,
        (tailVarianceNormalizer P Y N0 n)⁻¹ * (2 * |B|) < ε :=
    hscaled_zero.eventually (Iio_mem_nhds hε)
  have hEqZero :
      (fun n ↦
        ∑ i : Fin (A.rowLength n),
          ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂P) =ᶠ[atTop]
        fun _ ↦ 0 := by
    filter_upwards [hsmall] with n hn
    have hterm :
        ∀ i : Fin (A.rowLength n),
          ∫ ω, Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) ω ∂P = 0 := by
      intro i
      have hpoint : ∀ ω, ¬ ε < |A n i ω| := by
        intro ω
        exact not_lt_of_ge ((tailStandardizedCenteredArray_abs_le
          P Y B N0 hY_meas hY_bound hVar0 n i ω).trans hn.le)
      have hzero :
          Set.indicator {ω | ε < |A n i ω|} (fun ω ↦ (A n i ω) ^ 2) =
            fun _ : Ω ↦ (0 : ℝ) := by
        funext ω
        simp [hpoint ω]
      rw [hzero, integral_zero]
    simp [hterm]
  -- once every row entry is uniformly below `ε`, the truncated second moments vanish.
  exact (tendsto_congr' hEqZero).2 tendsto_const_nhds

/-- If the raw series converges almost surely and the cumulative tail variance diverges,
the normalized raw tail sums tend to zero almost surely. -/
private lemma ae_tendsto_normalizedTailRawSums_zero
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N0 : ℕ)
    (hY_ae :
      ∀ᵐ ω ∂P, ∃ s : ℝ,
        Tendsto
          (fun n ↦ partialSum Y n ω)
          atTop (𝓝 s))
    (hσ_tendsto : Tendsto (tailVarianceNormalizer P Y N0) atTop atTop) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun n : ℕ ↦
          (tailVarianceNormalizer P Y N0 n)⁻¹ *
            Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω))
        atTop (𝓝 0) := by
  filter_upwards [hY_ae] with ω hω
  rcases hω with ⟨s, hs⟩
  have hTail_eq :
      (fun n : ℕ ↦ Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω)) =
        fun n ↦
          Finset.sum (Finset.range (N0 + (n + 1))) (fun k ↦ Y k ω) -
            Finset.sum (Finset.range N0) (fun k ↦ Y k ω) := by
    funext n
    have hdiff := partialSum_sub_eq_sum_Ico Y (Nat.le_add_right N0 (n + 1)) ω
    simpa [partialSum, Finset.sum_Ico_eq_sum_range] using hdiff.symm
  have hTail_tendsto :
      Tendsto
        (fun n : ℕ ↦ Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω))
        atTop
        (𝓝
          (s - Finset.sum (Finset.range N0) (fun k ↦ Y k ω))) := by
    have hshift :
        Tendsto
          (fun n : ℕ ↦ Finset.sum (Finset.range (N0 + (n + 1))) (fun k ↦ Y k ω))
          atTop (𝓝 s) := by
      have hsRange : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, Y k ω) atTop (𝓝 s) := hs
      refine (hsRange.comp (tendsto_add_atTop_nat (N0 + 1))).congr (fun n ↦ ?_)
      change (∑ k ∈ Finset.range (n + (N0 + 1)), Y k ω) =
        ∑ k ∈ Finset.range (N0 + (n + 1)), Y k ω
      rw [Nat.add_left_comm n N0 1]
    simpa [hTail_eq] using hshift.sub tendsto_const_nhds
  have hinv :
      Tendsto (fun n : ℕ ↦ (tailVarianceNormalizer P Y N0 n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hσ_tendsto
  -- the tail sums converge to a finite value while the normalizer diverges.
  simpa [mul_comm] using hinv.mul hTail_tendsto

/-- A sequence of Dirac probability laws cannot converge weakly to the
standard Gaussian law. -/
private lemma not_tendsto_gaussian_of_diracSequence
    (c : ℕ → ℝ) :
    ¬ Tendsto
      (fun n ↦ diracProba (c n))
      atTop
      (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  intro h
  have hchar := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h (1 : ℝ)
  have hchar' :
      Tendsto
        (fun n ↦ charFun (((diracProba (c n) : ProbabilityMeasure ℝ) : Measure ℝ)) (1 : ℝ))
        atTop
        (𝓝
          (charFun (((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ))
            (1 : ℝ))) := by
    simpa using hchar
  have hnorm :
      Tendsto
        (fun n ↦ ‖charFun (((diracProba (c n) : ProbabilityMeasure ℝ) : Measure ℝ)) (1 : ℝ)‖)
        atTop
        (𝓝
          ‖charFun (((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ) : Measure ℝ))
            (1 : ℝ)‖) :=
    hchar'.norm
  have hnorm' :
      Tendsto
        (fun _ : ℕ ↦ (1 : ℝ))
        atTop
        (𝓝 (Real.exp (-(1 ^ 2 / 2 : ℝ)))) := by
    simpa [MeasureTheory.diracProba, MeasureTheory.charFun_dirac,
      ProbabilityTheory.charFun_gaussianReal, Complex.norm_exp] using hnorm
  have hEq : (1 : ℝ) = Real.exp (-(1 ^ 2 / 2 : ℝ)) :=
    tendsto_nhds_unique tendsto_const_nhds hnorm'
  have hexp_lt : Real.exp (-(1 ^ 2 / 2 : ℝ)) < 1 := by
    have hneg : (-(1 ^ 2 / 2 : ℝ)) < 0 := by norm_num
    exact Real.exp_lt_one_iff.mpr hneg
  exact (ne_of_lt hexp_lt) hEq.symm

/-- If an independent, measurable, uniformly bounded real sequence has almost surely
convergent partial sums, its variances are summable. -/
theorem summable_variance_of_ae_tendsto_partialSum
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (B : ℝ)
    (hY_meas : ∀ n, Measurable (Y n))
    (hY_indep : iIndepFun Y P)
    (hY_bound : ∀ n ω, |Y n ω| ≤ B)
    (hY_ae :
      ∀ᵐ ω ∂P, ∃ s : ℝ,
        Tendsto
          (fun n ↦ partialSum Y n ω)
          atTop (𝓝 s)) :
    Summable (fun n : ℕ ↦ Var[Y n; P]) := by
  by_contra hVar_notSummable
  rcases exists_variance_pos_of_not_summable P Y hVar_notSummable with ⟨N0, hVar0⟩
  have hTail_notSummable : ¬ Summable (fun n : ℕ ↦ Var[Y (N0 + n); P]) := by
    intro hTail
    apply hVar_notSummable
    have hTail' : Summable (fun n : ℕ ↦ Var[Y (n + N0); P]) := by
      refine hTail.congr ?_
      intro n
      rw [Nat.add_comm]
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ Var[Y n; P]) N0).1 hTail'
  let A := tailStandardizedCenteredArray P Y N0 hY_meas
  have hσ_tendsto :
      Tendsto (tailVarianceNormalizer P Y N0) atTop atTop :=
    tailVarianceNormalizer_tendsto_atTop P Y N0 hTail_notSummable
  have hA_indep : A.IsIndependent P :=
    tailStandardizedCenteredArray_isIndependent P Y N0 hY_meas hY_indep
  have hA_centered : A.IsCentered P :=
    tailStandardizedCenteredArray_isCentered P Y B N0 hY_meas hY_bound
  have hA_normed : A.IsNormed P :=
    tailStandardizedCenteredArray_isNormed P Y B N0 hY_meas hY_bound hVar0
  have hA_lindeberg : A.SatisfiesLindebergCondition P :=
    tailStandardizedCenteredArray_satisfiesLindeberg
      P Y B N0 hY_meas hY_indep hY_bound hVar0 hTail_notSummable
  have hGaussianLaw :
      Tendsto (fun n ↦ A.rowSumLaw P n) atTop
        (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
    exact
      ((@RealRandomVariableArray.lindeberg_feller_central_limit_theorem _ _ A P _
        hA_indep hA_centered hA_normed).1 hA_lindeberg).2
  have hRowSumDist :
      TendstoInDistribution (fun n ↦ A.rowSum n) atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    exact
      (tendstoInDistribution_iff_tendsto_limit_law
        (X := fun n ↦ A.rowSum n) (l := atTop) (μ := fun _ ↦ P)
        (Z := id) (μ' := gaussianReal 0 1)
        (ν := ⟨gaussianReal 0 1, inferInstance⟩)
        (hX := fun n ↦ (A.measurable_rowSum n).aemeasurable) HasLaw.id).2
        hGaussianLaw
  let raw : ℕ → Ω → ℝ := fun n ω ↦
    (tailVarianceNormalizer P Y N0 n)⁻¹ *
      Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω)
  have hRaw_ae :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ raw n ω) atTop (𝓝 0) :=
    ae_tendsto_normalizedTailRawSums_zero P Y N0 hY_ae hσ_tendsto
  have hRaw_tendsto :
      TendstoInMeasure P raw atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae ?_ hRaw_ae
    intro n
    exact
      ((partialSum_measurable (fun k ↦ Y (N0 + k)) (fun k ↦ hY_meas (N0 + k)) (n + 1)).const_mul
        ((tailVarianceNormalizer P Y N0 n)⁻¹)).aestronglyMeasurable
  let c : ℕ → ℝ := fun n ↦
    -((tailVarianceNormalizer P Y N0 n)⁻¹ *
      Finset.sum (Finset.range (n + 1)) (fun k ↦ P[Y (N0 + k)]))
  have hRow_eq :
      ∀ n, A.rowSum n =ᵐ[P] fun ω ↦ raw n ω + c n := by
    intro n
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    -- split the centered row sum into the raw tail sum and the deterministic mean correction.
    calc
      A.rowSum n ω
          = (tailVarianceNormalizer P Y N0 n)⁻¹ *
              Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω - P[Y (N0 + k)]) := by
                simpa [A] using tailStandardizedCenteredArray_rowSum_eq P Y N0 hY_meas n ω
      _ = (tailVarianceNormalizer P Y N0 n)⁻¹ *
            (Finset.sum (Finset.range (n + 1)) (fun k ↦ Y (N0 + k) ω) -
              Finset.sum (Finset.range (n + 1)) (fun k ↦ P[Y (N0 + k)])) := by
              rw [Finset.sum_sub_distrib]
      _ = raw n ω + c n := by
            simp [raw, c]
            ring
  have hSumDist :
      TendstoInDistribution (fun n ↦ fun ω ↦ raw n ω + c n)
        atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    refine MeasureTheory.TendstoInDistribution.congr
      (fun n ↦ hRow_eq n) (Filter.Eventually.of_forall fun x ↦ rfl) hRowSumDist
  have hNegRaw_ae :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ -raw n ω) atTop (𝓝 0) := by
    filter_upwards [hRaw_ae] with ω hω
    simpa using hω.neg
  have hNegRaw_tendsto :
      TendstoInMeasure P (fun n ↦ fun ω ↦ -raw n ω) atTop (fun _ ↦ (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_ae ?_ hNegRaw_ae
    intro n
    exact
      (((partialSum_measurable (fun k ↦ Y (N0 + k)) (fun k ↦ hY_meas (N0 + k)) (n + 1)).const_mul
        ((tailVarianceNormalizer P Y N0 n)⁻¹)).aestronglyMeasurable).neg
  have hConstDist :
      TendstoInDistribution (fun n ↦ fun _ : Ω ↦ c n)
        atTop id (fun _ ↦ P) (gaussianReal 0 1) := by
    have hcancel :
        TendstoInDistribution
          (fun n ↦ fun ω ↦ (raw n ω + c n) + (-raw n ω))
          atTop (fun ω ↦ id ω + 0) (fun _ ↦ P) (gaussianReal 0 1) :=
      hSumDist.add_of_tendstoInMeasure_const hNegRaw_tendsto
        (fun n ↦
          (((partialSum_measurable (fun k ↦ Y (N0 + k)) (fun k ↦ hY_meas (N0 + k)) (n + 1)).const_mul
            ((tailVarianceNormalizer P Y N0 n)⁻¹)).aemeasurable).neg)
    have hcancel_eq : (fun n ω ↦ (raw n ω + c n) + (-raw n ω)) = (fun n _ ↦ c n) := by
      funext n ω
      rw [add_comm (raw n ω) (c n), add_assoc, add_neg_cancel, add_zero]
    simpa only [hcancel_eq, add_zero] using hcancel
  have hConstLaw :
      Tendsto (fun n ↦ diracProba (c n)) atTop
        (𝓝 ((⟨gaussianReal 0 1, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
    have hLaw :=
      (tendstoInDistribution_iff_tendsto_limit_law
        (X := fun n ↦ fun _ : Ω ↦ c n) (l := atTop) (μ := fun _ ↦ P)
        (Z := id) (μ' := gaussianReal 0 1)
        (ν := ⟨gaussianReal 0 1, inferInstance⟩)
        (hX := fun n ↦ measurable_const.aemeasurable) HasLaw.id).1 hConstDist
    simpa [MeasureTheory.diracProba] using hLaw
  exact not_tendsto_gaussian_of_diracSequence c hConstLaw

end

end ProbabilityTheory
