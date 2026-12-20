/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.Stieltjes
import ReasLib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Atomic Lebesgue–Stieltjes measures

A weighted sum of step functions with summable nonnegative weights defines a
Stieltjes function whose measure is the corresponding sum of weighted Dirac
masses. An unweighted counting sum of Dirac measures along a real sequence is a
Lebesgue–Stieltjes measure exactly when the sequence has no cluster point. In
that case a signed count anchored at zero gives a Stieltjes function for the
measure.
-/

public section

open Filter Set
open scoped ENNReal Topology

noncomputable section

namespace MeasureTheory.Measure

/-- The atomic step `t ↦ ∑ n αₙ 1_[xₙ,∞)(t)` for atoms `x n` and nonnegative weights `α n`. -/
@[expose] def atomicStep (x : ℕ → ℝ) (α : ℕ → NNReal) : ℝ → ℝ :=
  fun t ↦ ∑' n, (α n : ℝ) * Set.indicator (Set.Ici (x n)) (fun _ ↦ (1 : ℝ)) t

/-- The explicit weighted step function agrees with the cumulative mass of
the weighted atomic measure on the rays `(-∞, t]`. -/
theorem atomicStep_eq_measureReal_Iic
    (x : ℕ → ℝ) (α : ℕ → NNReal) (t : ℝ) :
    atomicStep x α t =
      (Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))).real (Iic t) := by
  -- Expand both sides into the same weighted indicator series.
  have hmass :
      (Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))) (Iic t) =
        ∑' n, if x n ≤ t then (α n : ℝ≥0∞) else 0 := by
    rw [Measure.sum_apply _ measurableSet_Iic]
    refine tsum_congr fun n ↦ ?_
    by_cases hxt : x n ≤ t <;> simp [Measure.smul_apply, hxt]
  have hne (n : ℕ) : (if x n ≤ t then (α n : ℝ≥0∞) else 0) ≠ ⊤ := by
    split_ifs <;> simp
  rw [atomicStep, Measure.real_def, hmass, ENNReal.tsum_toReal_eq hne]
  refine tsum_congr fun n ↦ ?_
  by_cases hxt : x n ≤ t <;> simp [hxt]

/-- The atomic step of a sequence of atoms with summable nonnegative weights is monotone. -/
theorem monotone_atomicStep (x : ℕ → ℝ) (α : ℕ → NNReal) (hα : Summable α) :
    Monotone (atomicStep x α) := by
  intro a b hab
  rw [atomicStep_eq_measureReal_Iic, atomicStep_eq_measureReal_Iic]
  exact measureReal_mono (Iic_subset_Iic.mpr hab)
    (@measure_ne_top ℝ _ _ (isFiniteMeasure_sum_smul_dirac x α hα) (Iic b))

/-- The Lebesgue–Stieltjes measure of the atomic step with summable nonnegative weights
is the sum of the Dirac measures at the atoms, scaled by those weights. -/
theorem stieltjesFunction_atomicStep_measure (x : ℕ → ℝ) (α : ℕ → NNReal) (hα : Summable α) :
    ((monotone_atomicStep x α hα).stieltjesFunction).measure =
      Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n)) := by
  let μ : Measure ℝ := Measure.sum (fun n ↦ (α n : ℝ≥0∞) • Measure.dirac (x n))
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_sum_smul_dirac x α hα
  let F := ProbabilityTheory.finiteCdf μ (hfinite := hμ)
  have hfun : atomicStep x α = (F : ℝ → ℝ) := by
    funext t
    exact (atomicStep_eq_measureReal_Iic x α t).trans
      (@ProbabilityTheory.finiteCdf_apply μ hμ t).symm
  have hstieltjes : (monotone_atomicStep x α hα).stieltjesFunction = F := by
    ext t
    rw [Monotone.stieltjesFunction_eq, hfun]
    exact F.rightLim_eq t
  rw [hstieltjes]
  exact ProbabilityTheory.finiteCdf_measure μ (hfinite := hμ)

/-- The counting Dirac sum is the pushforward of counting measure on `ℕ`
along the sequence `x`. -/
private theorem countingDiracSum_eq_map_count (x : ℕ → ℝ) :
    Measure.sum (fun n ↦ Measure.dirac (x n)) = (Measure.count : Measure ℕ).map x := by
  have hx : Measurable x := measurable_of_countable x
  rw [Measure.count, Measure.map_sum hx.aemeasurable]
  simp only [Measure.map_dirac' hx]

/-- If the sequence `x` has no cluster point, then every closed interval
contains values of `x` at only finitely many indices. -/
private theorem finitePreimageIcc_of_noLimitPoint (x : ℕ → ℝ)
    (hno : ∀ y : ℝ, ¬ MapClusterPt y atTop x) {a b : ℝ} (_hab : a ≤ b) :
    {n : ℕ | x n ∈ Set.Icc a b}.Finite := by
  by_contra hfinite
  have hinfinite : {n : ℕ | x n ∈ Set.Icc a b}.Infinite :=
    Set.not_finite.mp hfinite
  have hfreq : ∃ᶠ n in atTop, x n ∈ Set.Icc a b :=
    (Nat.frequently_atTop_iff_infinite).2 hinfinite
  obtain ⟨y, _, hcluster⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently hfreq
  exact hno y hcluster

/-- If bounded closed intervals have finite preimages, then bounded half-open intervals
have finite counting mass. -/
private theorem countPreimageIoc_neTop_of_localFinite (x : ℕ → ℝ)
    (hloc : ∀ {a b : ℝ}, a ≤ b → {n : ℕ | x n ∈ Set.Icc a b}.Finite) {a b : ℝ}
    (hab : a ≤ b) :
    (Measure.count : Measure ℕ) (x ⁻¹' Set.Ioc a b) ≠ ⊤ := by
  have hfinite :
      {n : ℕ | x n ∈ Set.Ioc a b}.Finite := by
    refine (hloc hab).subset ?_
    intro n hn
    exact ⟨le_of_lt hn.1, hn.2⟩
  exact (Measure.count_apply_lt_top.mpr hfinite).ne

/-- The anchored counting function attached to `x`, normalized so that
its increments over `(a, b]` count the atoms of `x` in that interval. -/
private def anchoredCountingFunction (x : ℕ → ℝ) : ℝ → ℝ :=
  fun t ↦
    if 0 ≤ t then
      (Measure.count : Measure ℕ).real (x ⁻¹' Set.Ioc 0 t)
    else
      -((Measure.count : Measure ℕ).real (x ⁻¹' Set.Ioc t 0))

/-- The pushforward of counting measure is locally finite when bounded closed intervals
have finite preimages. -/
private theorem isLocallyFiniteMeasure_map_count (x : ℕ → ℝ)
    (hloc : ∀ {a b : ℝ}, a ≤ b → {n : ℕ | x n ∈ Set.Icc a b}.Finite) :
    IsLocallyFiniteMeasure ((Measure.count : Measure ℕ).map x) := by
  refine ⟨fun t ↦ ⟨Ioc (t - 1) (t + 1), ?_, ?_⟩⟩
  · exact Ioc_mem_nhds (by linarith) (by linarith)
  · rw [Measure.map_apply (measurable_of_countable x) measurableSet_Ioc]
    exact (countPreimageIoc_neTop_of_localFinite x hloc (by linarith)).lt_top

/-- The signed count anchored at zero is the anchored cumulative mass of the pushforward
of counting measure. -/
private theorem anchoredCountingFunction_eq_anchoredCumulative (x : ℕ → ℝ) (t : ℝ) :
    anchoredCountingFunction x t = anchoredCumulative ((Measure.count : Measure ℕ).map x) t := by
  simp only [anchoredCountingFunction, anchoredCumulative, Measure.real_def,
    Measure.map_apply (measurable_of_countable x) measurableSet_Ioc]

/-- From `a` to `b` with `a ≤ b`, the anchored count increases by the number of indices
whose sequence values lie in `(a, b]`. -/
private theorem anchoredCountingFunction_intervalFormula (x : ℕ → ℝ)
    (hloc : ∀ {a b : ℝ}, a ≤ b → {n : ℕ | x n ∈ Set.Icc a b}.Finite) {a b : ℝ}
    (hab : a ≤ b) :
    anchoredCountingFunction x b - anchoredCountingFunction x a =
      (Measure.count : Measure ℕ).real (x ⁻¹' Set.Ioc a b) := by
  rw [anchoredCountingFunction_eq_anchoredCumulative, anchoredCountingFunction_eq_anchoredCumulative,
    @anchoredCumulative_sub _ (isLocallyFiniteMeasure_map_count x hloc) _ _ hab]
  simp only [Measure.real_def, Measure.map_apply (measurable_of_countable x) measurableSet_Ioc]

/-- The anchored counting function is monotone once every bounded
interval contains values of `x` at only finitely many indices. -/
private theorem anchoredCountingFunction_monotone (x : ℕ → ℝ)
    (hloc : ∀ {a b : ℝ}, a ≤ b → {n : ℕ | x n ∈ Set.Icc a b}.Finite) :
    Monotone (anchoredCountingFunction x) := by
  intro a b hab
  -- The interval increment is a nonnegative counting mass.
  rw [← sub_nonneg, anchoredCountingFunction_intervalFormula x hloc hab]
  exact measureReal_nonneg

/-- A finite set contained in `(t, u]` leaves a right-neighborhood of
`t` inside `(t, u]` with no points of the set. -/
private theorem finiteSet_exists_rightGapWithin {s : Set ℝ} (hs : s.Finite) {t u : ℝ}
    (htu : t < u) (hsub : s ⊆ Set.Ioc t u) :
    ∃ ε > 0, ε < u - t ∧ ∀ y ∈ s, y ∉ Set.Ioc t (t + ε) := by
  classical
  by_cases hs_nonempty : s.Nonempty
  · let fs : Finset ℝ := hs.toFinset
    have hfs_nonempty : fs.Nonempty := by
      simpa [fs] using hs_nonempty
    let c : ℝ := fs.min' hfs_nonempty
    have hc_mem : c ∈ s := by
      simpa [fs] using (hs.mem_toFinset.mp (Finset.min'_mem fs hfs_nonempty))
    have htc : t < c := (hsub hc_mem).1
    have hc_lower : ∀ y ∈ s, c ≤ y := by
      intro y hy
      have hy_finset : y ∈ fs := hs.mem_toFinset.mpr hy
      exact Finset.min'_le fs y hy_finset
    let ε : ℝ := min ((u - t) / 2) ((c - t) / 2)
    refine ⟨ε, ?_, ?_, ?_⟩
    · have hhalf_ut : 0 < (u - t) / 2 := by linarith
      have hhalf_ct : 0 < (c - t) / 2 := by linarith
      exact lt_min hhalf_ut hhalf_ct
    · have hε : ε ≤ (u - t) / 2 := min_le_left _ _
      linarith
    · intro y hy hyIoc
      have hyc : c ≤ y := hc_lower y hy
      have hylt : y < c := by
        have hε : ε ≤ (c - t) / 2 := min_le_right _ _
        have hylt' : y ≤ t + ε := hyIoc.2
        have hylt'' : y < t + (c - t) / 2 := by
          linarith
        linarith
      exact not_lt_of_ge hyc hylt
  · refine ⟨(u - t) / 2, by linarith, by linarith, ?_⟩
    · intro y hy
      exact (hs_nonempty ⟨y, hy⟩).elim

/-- The anchored counting function is eventually constant on a sufficiently
small right-neighborhood of each point. -/
private theorem anchoredCountingFunction_eventuallyEq_right (x : ℕ → ℝ)
    (hloc : ∀ {a b : ℝ}, a ≤ b → {n : ℕ | x n ∈ Set.Icc a b}.Finite) (t : ℝ) :
    ∃ ε > 0,
      Set.Icc t (t + ε) ∈ 𝓝[Set.Ici t] t ∧
        ∀ y ∈ Set.Icc t (t + ε), anchoredCountingFunction x y = anchoredCountingFunction x t := by
  let s : Set ℝ := x '' {n : ℕ | x n ∈ Ioc t (t + 1)}
  have hfinite : {n : ℕ | x n ∈ Ioc t (t + 1)}.Finite :=
    (hloc (show t ≤ t + 1 by linarith)).subset fun _ hn ↦ ⟨hn.1.le, hn.2⟩
  have hs_finite : s.Finite := hfinite.image x
  have hs_subset : s ⊆ Ioc t (t + 1) := by
    rintro _ ⟨n, hn, rfl⟩
    exact hn
  obtain ⟨ε, hεpos, hεlt, hgap⟩ :=
    finiteSet_exists_rightGapWithin hs_finite (show t < t + 1 by linarith) hs_subset
  refine ⟨ε, hεpos, ?_, ?_⟩
  · rw [mem_nhdsGE_iff_exists_Icc_subset]
    exact ⟨t + ε, by linarith, subset_rfl⟩
  · intro y hy
    have hempty : x ⁻¹' Ioc t y = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro n hn
      have hy_upper : y ≤ t + 1 := by linarith [hy.2]
      exact hgap (x n) ⟨n, ⟨hn.1, hn.2.trans hy_upper⟩, rfl⟩
        ⟨hn.1, hn.2.trans hy.2⟩
    apply sub_eq_zero.mp
    rw [anchoredCountingFunction_intervalFormula x hloc hy.1, hempty, measureReal_empty]

/-- The anchored counting function is right-continuous. -/
private theorem anchoredCountingFunction_continuousWithinAt_Ici (x : ℕ → ℝ)
    (hloc : ∀ {a b : ℝ}, a ≤ b → {n : ℕ | x n ∈ Set.Icc a b}.Finite) (t : ℝ) :
    ContinuousWithinAt (anchoredCountingFunction x) (Set.Ici t) t := by
  obtain ⟨ε, _, hmem, hconst⟩ := anchoredCountingFunction_eventuallyEq_right x hloc t
  have hEq :
      anchoredCountingFunction x =ᶠ[𝓝[Set.Ici t] t]
        fun _ : ℝ ↦ anchoredCountingFunction x t := by
    refine Filter.mem_of_superset hmem ?_
    intro y hy
    exact hconst y hy
  -- Eventual constancy on a right-neighborhood gives right continuity.
  exact tendsto_const_nhds.congr' hEq.symm

/-- The anchored counting function defines the Stieltjes function whose
measure realizes the counting Dirac sum. -/
private noncomputable def countingDiracStieltjesFunction (x : ℕ → ℝ)
    (hno : ∀ y : ℝ, ¬ MapClusterPt y atTop x) : StieltjesFunction ℝ :=
  { toFun := anchoredCountingFunction x
    mono' := anchoredCountingFunction_monotone x (finitePreimageIcc_of_noLimitPoint x hno)
    right_continuous' :=
      anchoredCountingFunction_continuousWithinAt_Ici x
        (finitePreimageIcc_of_noLimitPoint x hno) }

/-- The anchored Stieltjes function evaluates to the anchored counting
function. -/
private theorem countingDiracStieltjesFunction_apply (x : ℕ → ℝ)
    (hno : ∀ y : ℝ, ¬ MapClusterPt y atTop x) (t : ℝ) :
    countingDiracStieltjesFunction x hno t = anchoredCountingFunction x t := rfl

/-- The Stieltjes measure associated to the anchored counting function is
exactly the counting Dirac sum. -/
private theorem countingDiracStieltjesFunction_measure_eq_sum_dirac (x : ℕ → ℝ)
    (hno : ∀ y : ℝ, ¬ MapClusterPt y atTop x) :
    (countingDiracStieltjesFunction x hno).measure = Measure.sum (fun n ↦ Measure.dirac (x n)) := by
  let μ : Measure ℝ := (Measure.count : Measure ℕ).map x
  have hμ : IsLocallyFiniteMeasure μ :=
    isLocallyFiniteMeasure_map_count x (finitePreimageIcc_of_noLimitPoint x hno)
  have hF : countingDiracStieltjesFunction x hno = @toStieltjesFunction μ hμ := by
    ext t
    rw [countingDiracStieltjesFunction_apply, @toStieltjesFunction_apply μ hμ t]
    exact anchoredCountingFunction_eq_anchoredCumulative x t
  rw [hF, countingDiracSum_eq_map_count]
  exact @toStieltjesFunction_measure μ hμ

/-- The counting measure `∑' n, δ_(x n)` is a Lebesgue--Stieltjes
measure exactly when the sequence `(x n)` has no limit point, under the standing σ-finiteness
assumption on the counting measure. -/
theorem exists_stieltjesFunction_sum_dirac_iff (x : ℕ → ℝ)
    (_hσ : SigmaFinite (Measure.sum fun n ↦ Measure.dirac (x n))) :
    (∃ F : StieltjesFunction ℝ, F.measure = Measure.sum (fun n ↦ Measure.dirac (x n))) ↔
      ∀ y : ℝ, ¬ MapClusterPt y atTop x := by
  constructor
  · intro hF y hy
    rcases hF with ⟨F, hF⟩
    have hfreq :
        ∃ᶠ n in atTop, x n ∈ Set.Ioo (y - 1) (y + 1) := by
      exact (mapClusterPt_iff_frequently.1 hy) (Set.Ioo (y - 1) (y + 1))
        (Ioo_mem_nhds (by linarith) (by linarith))
    have hinfIoo : {n : ℕ | x n ∈ Set.Ioo (y - 1) (y + 1)}.Infinite :=
      (Nat.frequently_atTop_iff_infinite).1 hfreq
    have hinfIoc : {n : ℕ | x n ∈ Set.Ioc (y - 1) (y + 1)}.Infinite := by
      refine hinfIoo.mono ?_
      intro n hn
      exact ⟨hn.1, hn.2.le⟩
    have htop :
        (Measure.sum (fun n ↦ Measure.dirac (x n))) (Set.Ioc (y - 1) (y + 1)) = ⊤ := by
      rw [countingDiracSum_eq_map_count, Measure.map_apply (measurable_of_countable x)
        measurableSet_Ioc, Measure.count_apply_eq_top]
      exact hinfIoc
    have hfinite :
        (Measure.sum (fun n ↦ Measure.dirac (x n))) (Set.Ioc (y - 1) (y + 1)) ≠ ⊤ := by
      rw [← hF, StieltjesFunction.measure_Ioc]
      simp
    exact hfinite htop
  · intro hno
    refine ⟨countingDiracStieltjesFunction x hno,
      countingDiracStieltjesFunction_measure_eq_sum_dirac x hno⟩

end MeasureTheory.Measure
