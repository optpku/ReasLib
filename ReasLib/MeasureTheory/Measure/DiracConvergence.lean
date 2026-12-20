/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.VagueConvergence
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import ReasLib.Analysis.Real.Sequence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Compact

/-!
# Vague and weak convergence of Dirac measures

On a Polish metric space, Dirac masses at points escaping every compact
set converge vaguely to zero. On the real line, the point masses at
natural numbers illustrate this behavior, while the bounded continuous
test function `x ↦ cos (π * x)` rules out a weak limit. The module also
rules out a weak limit for real-indexed point masses as the index tends
to positive infinity.

Real probability measures converge weakly to the point mass at zero if
the mass of `{x | ε < |x|}` tends to zero for each positive `ε`.
-/

public section

open Filter
open scoped BoundedContinuousFunction CompactlySupported Topology

namespace MeasureTheory

/-- On a Polish metric space with its Borel σ-algebra, Dirac masses at points that
eventually leave every compact set converge vaguely to the zero measure. -/
theorem radonMeasureVaguelyConvergesTo_dirac_zero_of_tendsto_cocompact
    {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    (x : ℕ → E) (hx : Tendsto x atTop (cocompact E)) :
    radonMeasureVaguelyConvergesTo (fun n ↦ Measure.dirac (x n)) 0 := by
  rw [radonMeasureVaguelyConvergesTo_iff]
  refine ⟨IsRadonMeasure.of_isFiniteMeasure_of_polishSpace 0,
    fun n ↦ IsRadonMeasure.of_isFiniteMeasure_of_polishSpace (Measure.dirac (x n)), ?_⟩
  intro f
  have hTest : Tendsto (fun n ↦ f (x n)) atTop (𝓝 0) :=
    (HasCompactSupport.is_zero_at_infty f.hasCompactSupport).comp hx
  simpa only [integral_dirac, integral_zero_measure] using hTest

/-- A compactly supported continuous real function vanishes at all sufficiently
large natural numbers. -/
private lemma eventually_eq_zero_natCast_of_compactSupport (f : C_c(ℝ, ℝ)) :
    ∀ᶠ n : ℕ in atTop, f (n : ℝ) = 0 := by
  have hCast : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop (cocompact ℝ) :=
    tendsto_natCast_atTop_atTop.mono_right atTop_le_cocompact
  have hOutside : ∀ᶠ x : ℝ in cocompact ℝ, x ∉ tsupport f :=
    f.hasCompactSupport.isCompact.compl_mem_cocompact
  exact (hCast.eventually hOutside).mono fun _ hn ↦ image_eq_zero_of_notMem_tsupport hn

/-- The integrals of a compactly supported continuous real function against the
Dirac masses at natural numbers tend to zero, since the function vanishes on a tail. -/
private lemma dirac_nat_testIntegrals_tendsto_zero (f : C_c(ℝ, ℝ)) :
    Tendsto (fun n : ℕ ↦ ∫ x, f x ∂Measure.dirac (n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_eq_zero_natCast_of_compactSupport f] with n hn
  simpa only [integral_dirac] using hn.symm

/-- Dirac masses at natural numbers in the real line converge vaguely to the zero
measure. Each compactly supported continuous test function is eventually zero at
the evaluation points, so its Dirac integrals are eventually zero. -/
theorem radonMeasureVaguelyConvergesTo_dirac_natCast_zero :
    radonMeasureVaguelyConvergesTo (fun n : ℕ ↦ Measure.dirac (n : ℝ)) 0 := by
  rw [radonMeasureVaguelyConvergesTo_iff]
  refine ⟨IsRadonMeasure.of_isFiniteMeasure_of_polishSpace 0,
    fun n ↦ IsRadonMeasure.of_isFiniteMeasure_of_polishSpace (Measure.dirac (n : ℝ)), ?_⟩
  intro f
  simpa only [integral_zero_measure] using dirac_nat_testIntegrals_tendsto_zero f

/-- Integrating `x ↦ cos (π * x)` against the Dirac probability at a natural number
`n` gives `(-1)^n`. -/
private lemma integral_diracProba_nat_cosPi_eq_negOnePow (n : ℕ) :
    ∫ y, Real.cos (Real.pi * y) ∂((diracProba (n : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ) =
      (-1 : ℝ) ^ n := by
  change (∫ y, Real.cos (Real.pi * y) ∂Measure.dirac (n : ℝ)) = (-1 : ℝ) ^ n
  rw [integral_dirac]
  simpa only [mul_comm] using Real.cos_nat_mul_pi n

/-- The sequence of Dirac probabilities at natural numbers in the real line has no
weak limit among finite measures. Its integrals against the bounded continuous
function `x ↦ cos (π * x)` alternate between `1` and `-1`. -/
theorem not_exists_tendsto_diracProba_toFiniteMeasure_natCast :
    ¬ ∃ μ : FiniteMeasure ℝ,
      Tendsto (fun n : ℕ ↦ (diracProba (n : ℝ)).toFiniteMeasure) atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  let cosPi : ℝ →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ ↦ Real.cos (Real.pi * x))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      1
      (fun x ↦ by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one (Real.pi * x))
  have hIntegral := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ cosPi
  have hDiracEval (n : ℕ) :
      (∫ y, cosPi y ∂(((diracProba (n : ℝ)).toFiniteMeasure : FiniteMeasure ℝ) : Measure ℝ)) =
        (-1 : ℝ) ^ n := by
    exact integral_diracProba_nat_cosPi_eq_negOnePow n
  simp only [hDiracEval] at hIntegral
  exact Real.not_exists_tendsto_neg_one_pow ⟨_, hIntegral⟩

/-- The real-indexed Dirac probabilities at points tending to positive infinity have
no weak limit among finite measures, since such a limit would also hold along the
natural-number subsequence. -/
theorem not_exists_tendsto_diracProba_toFiniteMeasure_real :
    ¬ ∃ μ : FiniteMeasure ℝ,
      Tendsto (fun x : ℝ ↦ (diracProba x).toFiniteMeasure) atTop (𝓝 μ) := by
  rintro ⟨μ, hμ⟩
  exact not_exists_tendsto_diracProba_toFiniteMeasure_natCast
    ⟨μ, hμ.comp tendsto_natCast_atTop_atTop⟩

/-- The Dirac masses at natural numbers in the real line converge vaguely to zero,
and the real-indexed Dirac probabilities have no weak finite-measure limit as
their locations tend to positive infinity. -/
theorem dirac_natCast_vague_zero_and_dirac_real_no_weakLimit :
    radonMeasureVaguelyConvergesTo (fun n : ℕ ↦ Measure.dirac (n : ℝ)) 0 ∧
      ¬ ∃ μ : FiniteMeasure ℝ,
        Tendsto (fun x : ℝ ↦ (diracProba x).toFiniteMeasure) atTop (𝓝 μ) :=
  ⟨radonMeasureVaguelyConvergesTo_dirac_natCast_zero,
    not_exists_tendsto_diracProba_toFiniteMeasure_real⟩

namespace ProbabilityMeasure

/-- If the masses of all strict tails `{x | ε < |x|}` with `ε > 0` tend to zero,
the integrals of a bounded continuous complex-valued function tend to its value at zero. -/
private lemma tendsto_integral_of_abs_tail
    {ν : ℕ → ProbabilityMeasure ℝ}
    (hTail : ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun n ↦ (ν n : Measure ℝ).real {x | ε < |x|}) atTop (𝓝 0))
    (f : BoundedContinuousFunction ℝ ℂ) :
    Tendsto (fun n ↦ ∫ x, f x ∂(ν n : Measure ℝ)) atTop (𝓝 (f 0)) := by
  let g : BoundedContinuousFunction ℝ ℂ := f - BoundedContinuousFunction.const ℝ (f 0)
  have hg0 : g 0 = 0 := by
    -- Proof comment: subtracting the constant `f 0` centers the test function at the limiting
    -- point `0`.
    simp [g]
  have hIntegralEq :
      (fun n ↦ ∫ x, f x ∂(ν n : Measure ℝ)) =
        fun n ↦ ∫ x, g x ∂(ν n : Measure ℝ) + f 0 := by
    funext n
    have hgInt : Integrable g (ν n : Measure ℝ) :=
      BoundedContinuousFunction.integrable (μ := (ν n : Measure ℝ)) g
    have hConstInt : Integrable (fun _ : ℝ ↦ (f 0 : ℂ)) (ν n : Measure ℝ) :=
      integrable_const _
    -- Proof comment: decompose `f` into its centered part plus the constant value at `0`.
    calc
      ∫ x, f x ∂(ν n : Measure ℝ) = ∫ x, (g x + f 0) ∂(ν n : Measure ℝ) := by
        congr 1 with x
        simp [g]
      _ = ∫ x, g x ∂(ν n : Measure ℝ) + ∫ x, (f 0 : ℂ) ∂(ν n : Measure ℝ) := by
        rw [integral_add hgInt hConstInt]
      _ = ∫ x, g x ∂(ν n : Measure ℝ) + f 0 := by
        simp
  rw [hIntegralEq]
  have hCentered :
      Tendsto (fun n ↦ ∫ x, g x ∂(ν n : Measure ℝ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.continuousAt_iff.1 g.continuous.continuousAt (ε / 4) (by positivity)
    let r : ℝ := δ / 2
    let s : Set ℝ := {x | r < |x|}
    have hrpos : 0 < r := by
      -- Proof comment: choose a smaller radius so points outside the tail set stay in the
      -- continuity-control ball around `0`.
      dsimp [r]
      exact half_pos hδpos
    have hs : MeasurableSet s := by
      exact measurableSet_lt measurable_const (continuous_id.abs.measurable)
    let C : ℝ := ‖g‖ + 1
    have hCpos : 0 < C := by
      dsimp [C]
      positivity
    have hTailSmall : ∀ᶠ n in atTop, (ν n : Measure ℝ).real s < ε / (4 * C) := by
      have hTail' : Tendsto (fun n ↦ (ν n : Measure ℝ).real s) atTop (𝓝 0) := by
        simpa [s, r] using hTail hrpos
      exact hTail' (Iio_mem_nhds (by positivity : 0 < ε / (4 * C)))
    filter_upwards [hTailSmall] with n hn
    have hgInt : Integrable g (ν n : Measure ℝ) :=
      BoundedContinuousFunction.integrable (μ := (ν n : Measure ℝ)) g
    have hs_lt_top : (ν n : Measure ℝ) s < ⊤ := by
      simp [s]
    have hscompl_lt_top : (ν n : Measure ℝ) sᶜ < ⊤ := by
      simp [s]
    have hSmallOnCompl : ∀ x ∈ sᶜ, ‖g x‖ ≤ ε / 4 := by
      intro x hx
      have hxle : |x| ≤ r := by
        dsimp [s] at hx
        exact le_of_not_gt hx
      have hrlt : r < δ := by
        dsimp [r]
        linarith
      have hxdist : dist x 0 < δ := by
        simpa [Real.dist_eq, abs_sub_comm] using lt_of_le_of_lt hxle hrlt
      have hxcont : dist (g x) (g 0) < ε / 4 := hδ hxdist
      -- Proof comment: outside the tail set, the centered test function is uniformly small.
      simpa [hg0, dist_eq_norm] using le_of_lt hxcont
    have hTailIntegral :
        ‖∫ x in s, g x ∂(ν n : Measure ℝ)‖ < ε / 4 := by
      have hBase :
          ‖∫ x in s, g x ∂(ν n : Measure ℝ)‖ ≤ ‖g‖ * (ν n : Measure ℝ).real s :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hs_lt_top
          (fun x _ ↦ BoundedContinuousFunction.norm_coe_le_norm g x)
      have hCmul :
          ‖g‖ * (ν n : Measure ℝ).real s ≤ C * (ν n : Measure ℝ).real s := by
        dsimp [C]
        gcongr
        linarith
      have hScaled :
          C * (ν n : Measure ℝ).real s < C * (ε / (4 * C)) := by
        gcongr
      have hRewrite : C * (ε / (4 * C)) = ε / 4 := by
        field_simp [hCpos.ne']
      exact lt_of_le_of_lt (hBase.trans hCmul) (hScaled.trans_eq hRewrite)
    have hComplIntegral :
        ‖∫ x in sᶜ, g x ∂(ν n : Measure ℝ)‖ ≤ ε / 4 := by
      have hBase :
          ‖∫ x in sᶜ, g x ∂(ν n : Measure ℝ)‖ ≤
            (ε / 4) * (ν n : Measure ℝ).real sᶜ :=
        MeasureTheory.norm_setIntegral_le_of_norm_le_const hscompl_lt_top hSmallOnCompl
      have hMassLeOne : (ν n : Measure ℝ).real sᶜ ≤ 1 := by
        calc
          (ν n : Measure ℝ).real sᶜ ≤ (ν n : Measure ℝ).real Set.univ := by
            exact MeasureTheory.measureReal_mono (by intro x _; simp)
          _ = 1 := by
            simp
      calc
        ‖∫ x in sᶜ, g x ∂(ν n : Measure ℝ)‖ ≤ (ε / 4) * (ν n : Measure ℝ).real sᶜ := hBase
        _ ≤ (ε / 4) * 1 := by
          gcongr
        _ = ε / 4 := by ring
    have hSplit := (integral_add_compl hs hgInt).symm
    -- Proof comment: split the centered integral into its tail part and near-zero part, each of
    -- which is small for large `n`.
    calc
      dist (∫ x, g x ∂(ν n : Measure ℝ)) 0 = ‖∫ x, g x ∂(ν n : Measure ℝ)‖ := by
        simp [dist_eq_norm]
      _ = ‖∫ x in s, g x ∂(ν n : Measure ℝ) + ∫ x in sᶜ, g x ∂(ν n : Measure ℝ)‖ := by
        rw [← hSplit]
      _ ≤ ‖∫ x in s, g x ∂(ν n : Measure ℝ)‖ + ‖∫ x in sᶜ, g x ∂(ν n : Measure ℝ)‖ := by
        exact norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := by
        linarith [le_of_lt hTailIntegral, hComplIntegral]
      _ = ε / 2 := by ring
      _ < ε := by linarith
  simpa [zero_add] using hCentered.add tendsto_const_nhds

/-- A sequence of real probability measures converges weakly to the Dirac probability
at zero if the masses of all strict tails `{x | ε < |x|}` with `ε > 0` tend to zero. -/
theorem tendsto_diracProba_zero_of_tail
    {ν : ℕ → ProbabilityMeasure ℝ}
    (hTail : ∀ ⦃ε : ℝ⦄, 0 < ε →
      Tendsto (fun n ↦ (ν n : Measure ℝ).real {x | ε < |x|}) atTop (𝓝 0)) :
    Tendsto ν atTop (𝓝 (diracProba (0 : ℝ))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  have hDirac :
      (∫ x, f x ∂((diracProba (0 : ℝ) : ProbabilityMeasure ℝ) : Measure ℝ)) = f 0 := by
    change (∫ x, f x ∂Measure.dirac (0 : ℝ)) = f 0
    rw [integral_dirac]
  rw [hDirac]
  exact tendsto_integral_of_abs_tail hTail f

end ProbabilityMeasure

end MeasureTheory
