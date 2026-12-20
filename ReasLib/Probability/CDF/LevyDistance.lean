/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.CDF.Convergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The Lévy distance for distribution functions

The Lévy distance is the infimum of the radii for which one CDF lies between
two copies of the other shifted horizontally and vertically by that radius.
The distance is symmetric, vanishes exactly when the functions agree, and
satisfies the triangle inequality. It is bounded above by the Lévy–Prokhorov
distance of the associated measures.

Convergence to zero in Lévy distance is equivalent to weak convergence of the
distribution functions, meaning pointwise convergence at continuity points of
the limit. The module also relates this convergence to weak convergence of the
associated probability measures.
-/

public section

open Filter MeasureTheory Metric
open scoped Topology

noncomputable section

namespace StieltjesFunction

/-- The Lévy distance on real distribution functions is the infimum of the nonnegative radii
`ε` for which `F x` stays between `G (x - ε) - ε` and `G (x + ε) + ε` for every `x`. -/
@[expose] def levyDistance (F G : StieltjesFunction ℝ)
    [hF : IsDistributionFunction F] [hG : IsDistributionFunction G] : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε}

/-- Unfolding `levyDistance F G` gives the textbook infimum formula for the Lévy distance. -/
theorem levyDistance_def
    (F G : StieltjesFunction ℝ) [IsDistributionFunction F] [IsDistributionFunction G] :
    levyDistance F G =
      sInf {ε : ℝ | 0 ≤ ε ∧ ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε} := rfl

/-- Evaluating the attached probability measure on `(-∞, x]`
recovers the distribution function value `F x`. -/
private theorem distributionFunctionProbabilityMeasure_apply_Iic
    (F : StieltjesFunction ℝ) [hF : IsDistributionFunction F] (x : ℝ) :
    (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Iic x) = ENNReal.ofReal (F x) := by
  -- Proof comment: The inverse CDF has underlying measure `F.measure`, and
  -- `StieltjesFunction.measure_Iic` turns the ray mass into the cdf increment from `-∞`.
  rw [ProbabilityTheory.cdfEquiv_symm_apply]
  simpa using StieltjesFunction.measure_Iic F hF.tendsto_atBot_zero x

/-- The mass of an interval `(a, b]` under the attached probability
measure is the corresponding Stieltjes increment `F b - F a`. -/
private theorem distributionFunctionProbabilityMeasure_apply_Ioc
    (F : StieltjesFunction ℝ) (hF : IsDistributionFunction F) (a b : ℝ) :
    (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Ioc a b) =
      ENNReal.ofReal (F b - F a) := by
  -- Proof comment: after identifying the owner measure with `F.measure`, the interval formula is
  -- exactly the defining Stieltjes increment computation.
  rw [ProbabilityTheory.cdfEquiv_symm_apply]
  exact StieltjesFunction.measure_Ioc F a b

/-- Any strict upper bound on `levyDistance F G` contains an
admissible textbook Lévy window radius. -/
theorem exists_levyWindow_of_levyDistance_lt
    (F G : StieltjesFunction ℝ) [hF : IsDistributionFunction F] [hG : IsDistributionFunction G]
    {η : ℝ} (hη : levyDistance F G < η) :
    ∃ ε, 0 ≤ ε ∧ ε < η ∧
      ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε := by
  let S : Set ℝ :=
    {ε : ℝ | 0 ≤ ε ∧ ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε}
  have hS_nonempty : S.Nonempty := by
    refine ⟨1, ?_⟩
    refine ⟨by norm_num, ?_⟩
    intro x
    constructor
    · -- Proof comment: the unit radius dominates the lower tail because cdf values lie in `[0, 1]`.
      linarith [hF.nonneg x, hG.le_one (x - 1)]
    · -- Proof comment: the same unit radius dominates the upper tail by the symmetric
      -- `[0, 1]` bounds on distribution-function values.
      linarith [hF.le_one x, hG.nonneg (x + 1)]
  have hsInf_lt : sInf S < η := by
    simpa [levyDistance_def, S] using hη
  obtain ⟨ε, hεS, hεlt⟩ := exists_lt_of_csInf_lt hS_nonempty hsInf_lt
  exact ⟨ε, hεS.1, hεlt, hεS.2⟩

/-- If the Lévy distances to `F` tend to zero, every strict lower bound on `F x`
eventually bounds `Fs n x` from below at a continuity point `x` of `F`. -/
private theorem eventually_lt_value_of_tendstoLevyDistanceZero
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (hFs : ∀ n, IsDistributionFunction (Fs n))
    (hlevy : Tendsto (fun n ↦ levyDistance (Fs n) F (hF := hFs n) (hG := hF)) atTop (𝓝 0))
    {x a : ℝ} (hx : ContinuousAt F x) (ha : a < F x) :
    ∀ᶠ n in atTop, a < Fs n x := by
  -- Proof comment: choose a Lévy radius smaller than both the continuity modulus at `x` and the
  -- error budget `F x - a`; the left inequality in the textbook window then forces `Fs n x > a`.
  let ε : ℝ := (F x - a) / 3
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hx ε hε
  let η : ℝ := min (δ / 2) ε
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hdist :
      ∀ᶠ n in atTop, levyDistance (Fs n) F (hF := hFs n) (hG := hF) < η :=
    (tendsto_order.1 hlevy).2 η hη
  filter_upwards [hdist] with n hn
  obtain ⟨r, hr_nonneg, hr_lt, hrwindow⟩ :=
    exists_levyWindow_of_levyDistance_lt (Fs n) F (hF := hFs n) (hG := hF) hn
  have hr_lt_δ : r < δ := by
    have hr_lt_halfδ : r < δ / 2 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    linarith
  have hr_lt_ε : r < ε := lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hdistLeft : dist (x - r) x < δ := by
    have hdistEq : dist (x - r) x = r := by
      rw [Real.dist_eq]
      ring_nf
      rw [abs_of_nonpos (neg_nonpos.mpr hr_nonneg), neg_neg]
    rw [hdistEq]
    exact hr_lt_δ
  have hleftClose : dist (F (x - r)) (F x) < ε := hδ hdistLeft
  have hwindowLower : F (x - r) - r ≤ Fs n x := (hrwindow x).1
  have hleftLower : F x - ε < F (x - r) := by
    have hleftClose' : |F (x - r) - F x| < ε := by
      simpa [Real.dist_eq] using hleftClose
    have habs := abs_lt.mp hleftClose'
    linarith
  dsimp [ε] at hε hr_lt_ε
  have hlower : F x - ε - r < Fs n x := by
    linarith
  have ha_lt : a < F x - ε - r := by
    dsimp [ε]
    nlinarith [ha, hr_lt_ε]
  exact lt_of_lt_of_le ha_lt hlower.le

/-- If the Lévy distances to `F` tend to zero, every strict upper bound on `F x`
eventually bounds `Fs n x` from above at a continuity point `x` of `F`. -/
private theorem eventually_gt_value_of_tendstoLevyDistanceZero
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (hFs : ∀ n, IsDistributionFunction (Fs n))
    (hlevy : Tendsto (fun n ↦ levyDistance (Fs n) F (hF := hFs n) (hG := hF)) atTop (𝓝 0))
    {x b : ℝ} (hx : ContinuousAt F x) (hb : F x < b) :
    ∀ᶠ n in atTop, Fs n x < b := by
  -- Proof comment: use a Lévy radius smaller than both the continuity modulus at `x` and the
  -- gap `b - F x`; then the right inequality in the textbook window bounds `Fs n x` by `b`.
  let ε : ℝ := (b - F x) / 3
  have hε : 0 < ε := by
    dsimp [ε]
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.1 hx ε hε
  let η : ℝ := min (δ / 2) ε
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hdist :
      ∀ᶠ n in atTop, levyDistance (Fs n) F (hF := hFs n) (hG := hF) < η :=
    (tendsto_order.1 hlevy).2 η hη
  filter_upwards [hdist] with n hn
  obtain ⟨r, hr_nonneg, hr_lt, hrwindow⟩ :=
    exists_levyWindow_of_levyDistance_lt (Fs n) F (hF := hFs n) (hG := hF) hn
  have hr_lt_δ : r < δ := by
    have hr_lt_halfδ : r < δ / 2 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    linarith
  have hr_lt_ε : r < ε := lt_of_lt_of_le hr_lt (min_le_right _ _)
  have hdistRight : dist (x + r) x < δ := by
    have hdistEq : dist (x + r) x = r := by
      rw [Real.dist_eq]
      ring_nf
      rw [abs_of_nonneg hr_nonneg]
    rw [hdistEq]
    exact hr_lt_δ
  have hrightClose : dist (F (x + r)) (F x) < ε := hδ hdistRight
  have hrightUpper : F (x + r) < F x + ε := by
    have hrightClose' : |F (x + r) - F x| < ε := by
      simpa [Real.dist_eq] using hrightClose
    have habs := abs_lt.mp hrightClose'
    linarith
  have hwindowUpper : Fs n x ≤ F (x + r) + r := (hrwindow x).2
  dsimp [ε] at hε hr_lt_ε
  have hupper : Fs n x < F x + ε + r := lt_of_le_of_lt hwindowUpper <| by linarith
  have hb_gt : F x + ε + r < b := by
    dsimp [ε]
    nlinarith [hb, hr_lt_ε]
  exact lt_trans hupper hb_gt

/-- Convergence of the Lévy distances to zero implies weak convergence of the
distribution functions, including the endpoint condition for unit masses. -/
private theorem distributionFunctionWeaklyConvergesTo_of_tendstoLevyDistanceZero
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (hFs : ∀ n, IsDistributionFunction (Fs n))
    (hlevy : Tendsto (fun n ↦ levyDistance (Fs n) F (hF := hFs n) (hG := hF)) atTop (𝓝 0)) :
    distribution_function_weakly_converges_to Fs F := by
  rw [weaklyConvergesTo_iff]
  refine ⟨hF.toIsDefectiveDistributionFunction, ?_, ?_, ?_⟩
  · -- Proof comment: every approximating distribution function is also defective after
    -- forgetting that the endpoint value equals `1`.
    intro n
    exact (hFs n).toIsDefectiveDistributionFunction
  · intro x hx
    -- Proof comment: squeeze `Fs n x` between nearby values of `F` using a Lévy window radius
    -- that is both smaller than the continuity modulus at `x` and smaller than the target error.
    rw [tendsto_order]
    constructor
    · intro a ha
      exact eventually_lt_value_of_tendstoLevyDistanceZero Fs F hF hFs hlevy hx ha
    · intro b hb
      exact eventually_gt_value_of_tendstoLevyDistanceZero Fs F hF hFs hlevy hx hb
  · -- Proof comment: the endpoint condition remains automatic because all endpoint masses equal
    -- `1` for honest distribution functions.
    have hFmass : (F.measure Set.univ).toReal = 1 := by
      rw [StieltjesFunction.measure_univ F hF.tendsto_atBot_zero hF.tendsto_atTop_one]
      simp
    have hFsmass : ∀ n, (((Fs n).measure Set.univ).toReal) = 1 := by
      intro n
      rw [StieltjesFunction.measure_univ (Fs n) (hFs n).tendsto_atBot_zero
        (hFs n).tendsto_atTop_one]
      simp
    have hFsOne :
        (fun n ↦ (((Fs n).measure Set.univ).toReal)) = fun _ : ℕ ↦ (1 : ℝ) := by
      funext n
      exact hFsmass n
    rw [hFmass, hFsOne]
    simp

/-- Thickening a closed left ray by a positive radius stays inside the
corresponding shifted closed left ray. -/
private theorem thickening_Iic_subset_shifted_Iic
    (x ε : ℝ) (_hε : 0 < ε) :
    Metric.thickening ε (Set.Iic x) ⊆ Set.Iic (x + ε) := by
  -- Proof comment: every point in the thickening lies within distance `< ε` of some `z ≤ x`, so
  -- it must lie below `z + ε`, hence below the shifted endpoint `x + ε`.
  intro y hy
  rcases Metric.mem_thickening_iff.mp hy with ⟨z, hz, hyz⟩
  have hy_lt : y < z + ε := by
    have hyz' : |y - z| < ε := by
      simpa [Real.dist_eq] using hyz
    exact sub_lt_iff_lt_add'.mp (abs_lt.mp hyz').2
  exact (lt_of_lt_of_le hy_lt <| by
    simpa [add_assoc, add_left_comm, add_comm] using add_le_add_right hz ε).le

/-- A strict bound on the Lévy–Prokhorov edistance between the associated
probability measures gives the lower Lévy window inequality. -/
private theorem lower_levyWindow_of_lt_levyProkhorovEDist
    (F G : StieltjesFunction ℝ) [hF : IsDistributionFunction F] [hG : IsDistributionFunction G]
    {c : ℝ}
    (hc : 0 < c)
    (hlt :
      MeasureTheory.levyProkhorovEDist
          (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)
          (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) <
        ENNReal.ofReal c)
    (x : ℝ) :
    G (x - c) - c ≤ F x := by
  -- Proof comment: apply the right-hand Lévy-Prokhorov set inequality to `(-∞, x - c]` and then
  -- bound its thickening by `(-∞, x]`.
  have hraw :
      (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) (Set.Iic (x - c)) ≤
        (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)
            (thickening c (Set.Iic (x - c))) +
          ENNReal.ofReal c := by
    simpa [ENNReal.toReal_ofReal hc.le] using
      (MeasureTheory.right_measure_le_of_levyProkhorovEDist_lt
        (μ := (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ))
        (ν := (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ))
        hlt measurableSet_Iic)
  have hsubset : thickening c (Set.Iic (x - c)) ⊆ Set.Iic x := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      thickening_Iic_subset_shifted_Iic (x - c) c hc
  have henn :
      ENNReal.ofReal (G (x - c)) ≤ ENNReal.ofReal (F x) + ENNReal.ofReal c := by
    calc
      ENNReal.ofReal (G (x - c)) =
          (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) (Set.Iic (x - c)) := by
        rw [distributionFunctionProbabilityMeasure_apply_Iic]
      _ ≤ (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)
            (thickening c (Set.Iic (x - c))) +
          ENNReal.ofReal c := hraw
      _ ≤ (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Iic x) +
          ENNReal.ofReal c := by
        exact add_le_add (measure_mono hsubset) le_rfl
      _ = ENNReal.ofReal (F x) + ENNReal.ofReal c := by
        rw [distributionFunctionProbabilityMeasure_apply_Iic]
  have hreal : G (x - c) ≤ F x + c := by
    have henn' : ENNReal.ofReal (G (x - c)) ≤ ENNReal.ofReal (F x + c) := by
      simpa [ENNReal.ofReal_add, hF.nonneg x, hc.le] using henn
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hF.nonneg x) hc.le)).mp henn'
  linarith

/-- A strict bound on the Lévy–Prokhorov edistance between the associated
probability measures gives the upper Lévy window inequality. -/
private theorem upper_levyWindow_of_lt_levyProkhorovEDist
    (F G : StieltjesFunction ℝ) [hF : IsDistributionFunction F] [hG : IsDistributionFunction G]
    {c : ℝ}
    (hc : 0 < c)
    (hlt :
      MeasureTheory.levyProkhorovEDist
          (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)
          (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) <
        ENNReal.ofReal c)
    (x : ℝ) :
    F x ≤ G (x + c) + c := by
  -- Proof comment: apply the left-hand Lévy-Prokhorov set inequality to `(-∞, x]` and then
  -- bound its thickening by the shifted ray `(-∞, x + c]`.
  have hraw :
      (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Iic x) ≤
        (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) (thickening c (Set.Iic x)) +
          ENNReal.ofReal c := by
    simpa [ENNReal.toReal_ofReal hc.le] using
      (MeasureTheory.left_measure_le_of_levyProkhorovEDist_lt
        (μ := (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ))
        (ν := (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ))
        hlt measurableSet_Iic)
  have hsubset : thickening c (Set.Iic x) ⊆ Set.Iic (x + c) :=
    thickening_Iic_subset_shifted_Iic x c hc
  have henn :
      ENNReal.ofReal (F x) ≤ ENNReal.ofReal (G (x + c)) + ENNReal.ofReal c := by
    calc
      ENNReal.ofReal (F x) =
          (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Iic x) := by
        rw [distributionFunctionProbabilityMeasure_apply_Iic]
      _ ≤ (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) (thickening c (Set.Iic x)) +
          ENNReal.ofReal c := hraw
      _ ≤ (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) (Set.Iic (x + c)) +
          ENNReal.ofReal c := by
        exact add_le_add (measure_mono hsubset) le_rfl
      _ = ENNReal.ofReal (G (x + c)) + ENNReal.ofReal c := by
        rw [distributionFunctionProbabilityMeasure_apply_Iic]
  have henn' : ENNReal.ofReal (F x) ≤ ENNReal.ofReal (G (x + c) + c) := by
    simpa [ENNReal.ofReal_add, hG.nonneg (x + c), hc.le] using henn
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hG.nonneg (x + c)) hc.le)).mp henn'

/-- The Lévy distance between two real distribution functions is at most the
Lévy–Prokhorov distance between their associated probability measures. -/
theorem levyDistance_le_levyProkhorovDist
    (F G : StieltjesFunction ℝ) [hF : IsDistributionFunction F] [hG : IsDistributionFunction G] :
    levyDistance F G ≤
      MeasureTheory.levyProkhorovDist
        (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)
        (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) := by
  let d : ℝ :=
    MeasureTheory.levyProkhorovDist
      (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)
      (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ)
  change levyDistance F G ≤ d
  -- Proof comment: for every positive slack `η`, the strict owner bound `d < d + η` yields the
  -- textbook two-sided cdf window with radius `d + η`; then `sInf` gives the desired inequality.
  refine le_of_forall_pos_le_add ?_
  intro η hη
  have hd_nonneg : 0 ≤ d := by
    simp [d, MeasureTheory.levyProkhorovDist]
  have hdη_pos : 0 < d + η := by
    linarith
  have hdist_lt : d < d + η := lt_add_of_pos_right d hη
  have hlt :
      MeasureTheory.levyProkhorovEDist
          (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)
          (ProbabilityTheory.cdfEquiv.symm ⟨G, hG⟩ : Measure ℝ) <
        ENNReal.ofReal (d + η) := by
    exact
      (ENNReal.lt_ofReal_iff_toReal_lt (MeasureTheory.levyProkhorovEDist_ne_top _ _)).2 <| by
        simpa [d, MeasureTheory.levyProkhorovDist] using hdist_lt
  let S : Set ℝ :=
    {ε : ℝ | 0 ≤ ε ∧ ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε}
  have hS_bdd : BddBelow S := ⟨0, fun ε hε ↦ hε.1⟩
  rw [levyDistance_def]
  refine csInf_le hS_bdd ?_
  refine ⟨by positivity, ?_⟩
  intro x
  exact ⟨lower_levyWindow_of_lt_levyProkhorovEDist F G hdη_pos hlt x,
    upper_levyWindow_of_lt_levyProkhorovEDist F G hdη_pos hlt x⟩

/-- A Lévy window for `(F, G)` automatically gives the
reversed window for `(G, F)` with the same radius. -/
private theorem levyWindow_symm
    (F G : StieltjesFunction ℝ) {ε : ℝ}
    (hwindow : ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε) :
    ∀ x : ℝ, F (x - ε) - ε ≤ G x ∧ G x ≤ F (x + ε) + ε := by
  -- Proof comment: evaluate the original two-sided window at `x - ε` and `x + ε` and then
  -- rearrange the resulting inequalities.
  intro x
  constructor
  · have hleft : F (x - ε) ≤ G ((x - ε) + ε) + ε := (hwindow (x - ε)).2
    have hleft' : F (x - ε) ≤ G x + ε := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hleft
    linarith
  · have hright : G ((x + ε) - ε) - ε ≤ F (x + ε) := (hwindow (x + ε)).1
    have hright' : G x - ε ≤ F (x + ε) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hright
    linarith

/-- Composing Lévy windows adds their radii. -/
private theorem levyWindow_add
    (F G H : StieltjesFunction ℝ) {ε δ : ℝ}
    (hFG : ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε)
    (hGH : ∀ x : ℝ, H (x - δ) - δ ≤ G x ∧ G x ≤ H (x + δ) + δ) :
    ∀ x : ℝ, H (x - (ε + δ)) - (ε + δ) ≤ F x ∧ F x ≤ H (x + (ε + δ)) + (ε + δ) := by
  -- Proof comment: first move from `H` to `G` using radius `δ`, then from `G` to `F` using
  -- radius `ε`; the error terms add linearly.
  intro x
  constructor
  · have hGH_left : H (x - (ε + δ)) - δ ≤ G (x - ε) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (hGH (x - ε)).1
    have hFG_left : G (x - ε) - ε ≤ F x := (hFG x).1
    linarith
  · have hFG_right : F x ≤ G (x + ε) + ε := (hFG x).2
    have hGH_right : G (x + ε) ≤ H (x + (ε + δ)) + δ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using (hGH (x + ε)).2
    linarith

/-- If the Lévy distance vanishes, then `F` lies pointwise below `G`. -/
private theorem pointwise_le_of_levyDistance_eq_zero
    (F G : StieltjesFunction ℝ) [IsDistributionFunction F] [IsDistributionFunction G]
    (hzero : levyDistance F G = 0) (x : ℝ) :
    F x ≤ G x := by
  -- Use arbitrarily small Lévy windows and right continuity of `G` at `x`.
  refine le_of_forall_pos_le_add ?_
  intro η hη
  have hcont : ContinuousWithinAt G (Set.Ici x) x := G.right_continuous x
  rw [Metric.continuousWithinAt_iff] at hcont
  rcases hcont (η / 2) (by positivity) with ⟨δ, hδpos, hδ⟩
  have hsmall : levyDistance F G < min δ (η / 2) := by
    simpa [hzero] using (lt_min hδpos (by positivity) : (0 : ℝ) < min δ (η / 2))
  obtain ⟨ε, hεnn, hεlt, hεwindow⟩ := exists_levyWindow_of_levyDistance_lt F G hsmall
  have hεδ : ε < δ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεη : ε < η / 2 := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hx_mem : x + ε ∈ Set.Ici x := by
    simp [Set.mem_Ici]
    nlinarith
  have hx_dist : dist (x + ε) x < δ := by
    rw [Real.dist_eq]
    have : x + ε - x = ε := by ring
    rw [this, abs_of_nonneg hεnn]
    exact hεδ
  have hclose : dist (G (x + ε)) (G x) < η / 2 := hδ hx_mem hx_dist
  have hG_upper : G (x + ε) < G x + η / 2 := by
    have hclose' : |G (x + ε) - G x| < η / 2 := by
      simpa [Real.dist_eq] using hclose
    linarith [abs_lt.mp hclose']
  have hwindowUpper : F x ≤ G (x + ε) + ε := (hεwindow x).2
  linarith

/-- Weak convergence of distribution functions gives convergence of
the attached interval masses on `Ioc` intervals whose endpoints are continuity points of the
limit distribution function. -/
private theorem tendsto_Ioc_mass_of_weakConvergence
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (hFs : ∀ n, IsDistributionFunction (Fs n))
    (h : distribution_function_weakly_converges_to Fs F) {a b : ℝ}
    (ha : ContinuousAt F a) (hb : ContinuousAt F b) :
    Tendsto
      (fun n ↦
        ProbabilityTheory.cdfEquiv.symm ⟨Fs n, hFs n⟩ (Set.Ioc a b))
      atTop
      (𝓝 (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ (Set.Ioc a b))) := by
  rcases (weaklyConvergesTo_iff Fs F).mp h with ⟨_, _, hpointwise, _⟩
  have ha_tendsto : Tendsto (fun n ↦ Fs n a) atTop (𝓝 (F a)) := hpointwise ha
  have hb_tendsto : Tendsto (fun n ↦ Fs n b) atTop (𝓝 (F b)) := hpointwise hb
  -- Proof comment: rewrite each interval mass as the Stieltjes increment `F b - F a`, so the
  -- convergence follows from subtraction of the endpoint limits.
  have hdiff :
      Tendsto (fun n ↦ Fs n b - Fs n a) atTop (𝓝 (F b - F a)) := hb_tendsto.sub ha_tendsto
  let μs : ℕ → ENNReal := fun n ↦
    (ProbabilityTheory.cdfEquiv.symm ⟨Fs n, hFs n⟩ : Measure ℝ) (Set.Ioc a b)
  have hEqF :
      (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Ioc a b) =
        ENNReal.ofReal (F b - F a) := by
    exact distributionFunctionProbabilityMeasure_apply_Ioc F hF a b
  have hEq :
      ∀ n,
        μs n = ENNReal.ofReal (Fs n b - Fs n a) := by
    intro n
    dsimp [μs]
    exact distributionFunctionProbabilityMeasure_apply_Ioc (Fs n) (hFs n) a b
  have hIoc :
      Tendsto (fun n ↦ ENNReal.ofReal (Fs n b - Fs n a)) atTop
        (𝓝 (ENNReal.ofReal (F b - F a))) := by
    simpa using ENNReal.tendsto_ofReal hdiff
  have hμs :
      Tendsto μs atTop
        (𝓝 ((ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Ioc a b))) := by
    exact Tendsto.congr' (Filter.Eventually.of_forall fun n ↦ (hEq n).symm) <| by
      simpa [hEqF] using hIoc
  have hμsNNReal :
      Tendsto (fun n ↦ (μs n).toNNReal) atTop
        (𝓝 (((ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) (Set.Ioc a b)).toNNReal)) := by
    exact
      (ENNReal.tendsto_toNNReal
        (measure_ne_top ((ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ)) _)).comp hμs
  simpa [μs, ProbabilityMeasure.coeFn_def] using hμsNNReal

/-- Every open neighborhood contains an `Ioc` interval with
continuity endpoints of the limiting distribution function. -/
private theorem exists_continuityIoc_mem_nhds_subset
    (F : StieltjesFunction ℝ) {G : Set ℝ}
    (hG : IsOpen G) {x : ℝ} (hx : x ∈ G) :
    ∃ a b : ℝ, ContinuousAt F a ∧ ContinuousAt F b ∧ a < b ∧
      Set.Ioc a b ∈ 𝓝 x ∧ Set.Ioc a b ⊆ G := by
  let C : Set ℝ := {y | ContinuousAt F y}
  have hC_dense : Dense C := by
    let D : Set ℝ := {y | ¬ ContinuousAt F y}
    have hD_countable : D.Countable := F.mono.countable_not_continuousAt
    have hD_dense : Dense Dᶜ := hD_countable.dense_compl ℝ
    simpa [C, D, Set.compl_ofPred] using hD_dense
  -- Proof comment: shrink to an open interval around `x`, then choose continuity points on the
  -- left and right using density of the continuity set.
  rcases mem_nhds_iff_exists_Ioo_subset.1 (hG.mem_nhds hx) with ⟨l, r, hxIoo, hsubset⟩
  obtain ⟨a, haC, ha_between⟩ := hC_dense.exists_between hxIoo.1
  obtain ⟨b, hbC, hb_between⟩ := hC_dense.exists_between hxIoo.2
  refine ⟨a, b, haC, hbC, ha_between.2.trans hb_between.1,
    Ioc_mem_nhds ha_between.2 hb_between.1, ?_⟩
  intro y hy
  have hy_left : l < y := lt_trans ha_between.1 hy.1
  have hy_right : y < r := lt_of_le_of_lt hy.2 hb_between.2
  exact hsubset ⟨hy_left, hy_right⟩

/-- Weak convergence of distribution functions induces
weak convergence of the attached probability measures. -/
theorem tendsto_probabilityMeasure_of_weaklyConvergesTo
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ)
    (hF : IsDistributionFunction F) (hFs : ∀ n, IsDistributionFunction (Fs n))
    (h : distribution_function_weakly_converges_to Fs F) :
    Tendsto
      (fun n ↦ ProbabilityTheory.cdfEquiv.symm ⟨Fs n, hFs n⟩)
      atTop (𝓝 (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩)) := by
  let C : Set ℝ := {x | ContinuousAt F x}
  let S : Set (Set ℝ) := {s | ∃ a ∈ C, ∃ b ∈ C, a < b ∧ Set.Ioc a b = s}
  have hS : IsPiSystem S := by
    simpa [S] using isPiSystem_Ioc_mem C C
  -- The continuity-endpoint intervals form a π-system that supplies neighborhoods.
  refine hS.tendsto_probabilityMeasure_of_tendsto_of_mem ?_ ?_ ?_
  · intro s hs
    rcases hs with ⟨a, _, b, _, _, rfl⟩
    exact measurableSet_Ioc
  · intro u hu x hx
    obtain ⟨a, b, ha, hb, hab, hnhds, hsub⟩ := exists_continuityIoc_mem_nhds_subset F hu hx
    refine ⟨Set.Ioc a b, ?_, hnhds, hsub⟩
    exact ⟨a, by simpa [C] using ha, b, by simpa [C] using hb, hab, rfl⟩
  · intro s hs
    rcases hs with ⟨a, haC, b, hbC, _hab, rfl⟩
    exact tendsto_Ioc_mass_of_weakConvergence
      Fs F hF hFs h (by simpa [C] using haC) (by simpa [C] using hbC)

/-- The Lévy distance is nonnegative on real distribution
functions. -/
theorem levyDistance_nonneg
    {F G : StieltjesFunction ℝ} [hF : IsDistributionFunction F] [hG : IsDistributionFunction G] :
    0 ≤ levyDistance F G := by
  -- Proof comment: every admissible Lévy radius is nonnegative by definition, so its infimum is
  -- also nonnegative.
  rw [levyDistance_def]
  exact Real.sInf_nonneg fun ε hε ↦ hε.1

/-- The Lévy distance is symmetric on real distribution
functions. -/
theorem levyDistance_comm
    {F G : StieltjesFunction ℝ} [IsDistributionFunction F] [IsDistributionFunction G] :
    levyDistance F G = levyDistance G F := by
  -- Proof comment: the admissible radii are identical after swapping `F` and `G`, because the
  -- textbook window is symmetric up to shifting the evaluation point by `± ε`.
  let SFG : Set ℝ :=
    {ε : ℝ | 0 ≤ ε ∧ ∀ x : ℝ, G (x - ε) - ε ≤ F x ∧ F x ≤ G (x + ε) + ε}
  let SGF : Set ℝ :=
    {ε : ℝ | 0 ≤ ε ∧ ∀ x : ℝ, F (x - ε) - ε ≤ G x ∧ G x ≤ F (x + ε) + ε}
  have hEq : SFG = SGF := by
    ext ε
    constructor
    · intro hε
      exact ⟨hε.1, levyWindow_symm F G hε.2⟩
    · intro hε
      exact ⟨hε.1, levyWindow_symm G F hε.2⟩
  simpa [levyDistance_def, SFG, SGF] using congrArg sInf hEq

-- Proof sketch: if the distance is zero, arbitrarily small textbook windows and right continuity
-- force pointwise equality in both directions.
/-- On distribution functions, the Lévy distance vanishes exactly
when the two functions are equal. -/
theorem levyDistance_eq_zero_iff
    {F G : StieltjesFunction ℝ} [IsDistributionFunction F] [IsDistributionFunction G] :
    levyDistance F G = 0 ↔ F = G := by
  constructor
  · intro h
    ext x
    apply le_antisymm
    · exact pointwise_le_of_levyDistance_eq_zero F G h x
    · have hsymm : levyDistance G F = 0 := by
        simpa [levyDistance_comm] using h
      exact pointwise_le_of_levyDistance_eq_zero G F hsymm x
  · intro h
    subst h
    apply le_antisymm
    · rw [levyDistance_def]
      refine csInf_le ?_ ?_
      · exact ⟨0, fun ε hε ↦ hε.1⟩
      · refine ⟨le_rfl, ?_⟩
        intro x
        constructor <;> simp
    · exact levyDistance_nonneg

/-- The Lévy distance satisfies the triangle inequality on real
distribution functions. -/
theorem levyDistance_triangle
    {F G H : StieltjesFunction ℝ}
    [IsDistributionFunction F] [IsDistributionFunction G] [IsDistributionFunction H] :
    levyDistance F H ≤ levyDistance F G + levyDistance G H := by
  -- Proof comment: compose an `ε`-window from `F` to `G` with a `δ`-window from `G` to `H`;
  -- the resulting radius is `ε + δ`, so the infimum satisfies the triangle inequality.
  refine le_of_forall_pos_le_add ?_
  intro η hη
  obtain ⟨ε, hεnn, hεlt, hεwindow⟩ :=
    exists_levyWindow_of_levyDistance_lt F G
      (lt_add_of_pos_right (levyDistance F G) (half_pos hη))
  obtain ⟨δ, hδnn, hδlt, hδwindow⟩ :=
    exists_levyWindow_of_levyDistance_lt G H
      (lt_add_of_pos_right (levyDistance G H) (half_pos hη))
  have hsum_window :
      ∀ x : ℝ, H (x - (ε + δ)) - (ε + δ) ≤ F x ∧ F x ≤ H (x + (ε + δ)) + (ε + δ) :=
    levyWindow_add F G H hεwindow hδwindow
  have hsum_mem :
      ε + δ ∈
        {ρ : ℝ | 0 ≤ ρ ∧ ∀ x : ℝ, H (x - ρ) - ρ ≤ F x ∧ F x ≤ H (x + ρ) + ρ} := by
    exact ⟨add_nonneg hεnn hδnn, hsum_window⟩
  have hsum_lt : ε + δ < levyDistance F G + levyDistance G H + η := by
    linarith
  rw [levyDistance_def]
  refine le_trans ?_ hsum_lt.le
  refine csInf_le ?_ hsum_mem
  exact ⟨0, fun ρ hρ ↦ hρ.1⟩

-- Proof sketch: transport source-facing weak convergence to the owner probability measures on
-- `ℝ`, use the Lévy-Prokhorov topology to get owner-distance convergence, and then bound the
-- source-facing Lévy distance above by that owner distance. The converse direction is already a
-- direct continuity-point argument from the textbook window definition.
/-- A sequence of real distribution functions converges weakly to
`F` exactly when its Lévy distances to `F` converge to `0`. -/
theorem weaklyConvergesTo_iff_tendsto_levyDistance_zero
    (Fs : ℕ → StieltjesFunction ℝ) (F : StieltjesFunction ℝ) :
    ∀ hF : IsDistributionFunction F,
      ∀ hFs : ∀ n, IsDistributionFunction (Fs n),
        distribution_function_weakly_converges_to Fs F ↔
      Tendsto (fun n ↦ levyDistance (Fs n) F (hF := hFs n) (hG := hF)) atTop (𝓝 0) := by
  intro hF hFs
  constructor
  · intro hconv
    have hμ :
        Tendsto
          (fun n ↦ ProbabilityTheory.cdfEquiv.symm ⟨Fs n, hFs n⟩)
          atTop (𝓝 (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩)) :=
      tendsto_probabilityMeasure_of_weaklyConvergesTo Fs F hF hFs hconv
    have hLP :
        Tendsto
          (fun n ↦
            MeasureTheory.LevyProkhorov.ofMeasure
              (ProbabilityTheory.cdfEquiv.symm ⟨Fs n, hFs n⟩))
          atTop
          (𝓝 (MeasureTheory.LevyProkhorov.ofMeasure
            (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩))) := by
      have hofMeasure :
          Tendsto MeasureTheory.LevyProkhorov.ofMeasure
            (𝓝 (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩))
            (𝓝 (MeasureTheory.LevyProkhorov.ofMeasure
              (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩))) :=
        MeasureTheory.LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto
      simpa only using! hofMeasure.comp hμ
    have hdist :
        Tendsto
          (fun n ↦
            MeasureTheory.levyProkhorovDist
              (ProbabilityTheory.cdfEquiv.symm ⟨Fs n, hFs n⟩ : Measure ℝ)
              (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ))
          atTop (𝓝 0) := by
      simpa [MeasureTheory.LevyProkhorov.dist_probabilityMeasure_def] using
        (tendsto_iff_dist_tendsto_zero.1 hLP)
    have hnonneg : ∀ n, 0 ≤ levyDistance (Fs n) F (hF := hFs n) (hG := hF) := by
      intro n
      exact levyDistance_nonneg (hF := hFs n) (hG := hF)
    have hbound :
        ∀ n,
          levyDistance (Fs n) F (hF := hFs n) (hG := hF) ≤
            MeasureTheory.levyProkhorovDist
              (ProbabilityTheory.cdfEquiv.symm ⟨Fs n, hFs n⟩ : Measure ℝ)
              (ProbabilityTheory.cdfEquiv.symm ⟨F, hF⟩ : Measure ℝ) := by
      intro n
      exact levyDistance_le_levyProkhorovDist (Fs n) F (hF := hFs n) (hG := hF)
    -- Proof comment: weak convergence transfers to the owner probability measures, hence to the
    -- Lévy-Prokhorov metric model; the source-facing Lévy distance is pointwise bounded above by
    -- that owner distance, so it also tends to `0`.
    exact squeeze_zero hnonneg hbound hdist
  · intro hlevy
    exact distributionFunctionWeaklyConvergesTo_of_tendstoLevyDistanceZero Fs F hF hFs hlevy

end StieltjesFunction
