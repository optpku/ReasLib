/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Martingale.SquareVariation
public import ReasLib.Probability.Process.Stopping
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Martingale.Convergence
public import ReasLib.MeasureTheory.Function.LpConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Probability.Martingale.Basic
import ReasLib.MeasureTheory.Function.L2

/-!
# The Petersburg martingale on a geometric waiting-time space

The sample space records the geometric waiting time for the first success of a
fair coin. The gain martingale doubles the stake on each successive trial and
has value one after the first success. Stopping at that success changes the
expectation from zero to one, and the stopped predictable square variation has
infinite expectation.

The gain and its complement also give martingales that converge almost surely
while failing to converge in `L²` and `L¹`, respectively. The gain has
square-integrable stages, and its complement has constant `L¹` norm.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 10 and 11.
-/

public section

open Filter MeasureTheory
open scoped ENNReal ProbabilityTheory Topology

namespace ProbabilityTheory.Petersburg.WaitingTime

set_option backward.isDefEq.respectTransparency false

/-- The geometric law on `ℕ` with success probability `1 / 2`. -/
noncomputable abbrev measure : Measure ℕ :=
  geometricMeasure ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩

/-- The filtration reveals the truncated waiting time
`ω ↦ min ω n`. -/
@[expose] noncomputable def filtration : Filtration ℕ (inferInstance : MeasurableSpace ℕ) :=
  { seq := fun n ↦ MeasurableSpace.comap (fun ω : ℕ ↦ min ω n) inferInstance
    mono' := by
      intro n m hnm s hs
      rcases MeasurableSpace.measurableSet_comap.1 hs with ⟨t, ht, rfl⟩
      refine MeasurableSpace.measurableSet_comap.2 ?_
      refine ⟨{k : ℕ | min k n ∈ t}, (Set.to_countable _).measurableSet, ?_⟩
      ext ω
      simp [Nat.min_assoc, Nat.min_eq_right hnm]
    le' := by
      intro n s hs
      exact Set.to_countable s |>.measurableSet }

/-- The finite stopping time `τ(ω) = ω + 1`. -/
@[expose] def stop : ℕ → ℕ := fun ω ↦ ω + 1

/-- The finite stopping time viewed as an `ℕ∞`-valued
stopping time. -/
@[expose] def stopWithTop : ℕ → ℕ∞ := fun ω ↦ (stop ω : ℕ∞)

/-- The Petersburg gain at time `n` is `1` after a success and `1 - 2^n` otherwise. -/
@[expose] def gain : ℕ → ℕ → ℝ :=
  fun n ω ↦ if ω < n then 1 else 1 - (2 : ℝ) ^ n

/-- The geometric singleton mass is the explicit power
`(1 / 2)^(n + 1)`. -/
theorem measure_singleton (n : ℕ) :
    measure ({n} : Set ℕ) = (1 / 2 : ENNReal) ^ (n + 1) := by
  let p : unitInterval := ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩
  have hp : p ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    norm_num [p] at h'
  change geometricMeasure p {n} = _
  rw [geometricMeasure_singleton hp]
  change ENNReal.ofReal ((1 - (1 / 2 : ℝ)) ^ n * (1 / 2)) = _
  rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← pow_succ,
    ENNReal.ofReal_pow (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  simp

/-- The singleton masses of the geometric counterexample expressed as
real numbers. -/
private theorem measureReal_singleton (n : ℕ) :
    measure.real ({n} : Set ℕ) = (1 / 2 : ℝ) ^ (n + 1) := by
  -- Convert the explicit `ENNReal` singleton mass into the real-valued measure.
  rw [Measure.real_def]
  rw [measure_singleton]
  norm_num

/-- The upper tail `{m | n ≤ m}` has geometric mass `(1 / 2)^n`. -/
private theorem measure_Ici (n : ℕ) :
    measure (Set.Ici n) = (1 / 2 : ENNReal) ^ n := by
  -- Sum the singleton masses on the finite prefix and convert the complement to the tail mass.
  have hsum :
      measure.real (Set.Iio n) =
        ∑ k ∈ Finset.range n, measure.real ({k} : Set ℕ) := by
    symm
    simpa using
      (sum_measureReal_singleton (Finset.range n) :
        (∑ k ∈ Finset.range n, measure.real ({k} : Set ℕ)) =
          measure.real (Finset.range n))
  have hsum' :
      measure.real (Set.Iio n) =
        ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) := by
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact measureReal_singleton k
  have hIio :
      measure.real (Set.Iio n) = 1 - (1 / 2 : ℝ) ^ n := by
    have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
      norm_num
    rw [hsum']
    calc
      ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) =
          (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [pow_succ', mul_comm]
      _ = (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ)) := by
            rw [hhalf]
      _ = 1 - (1 / 2 : ℝ) ^ n := by
            simpa using (geom_sum_mul_neg (1 / 2 : ℝ) n)
  have hreal :
      measure.real (Set.Ici n) = (1 / 2 : ℝ) ^ n := by
    rw [show Set.Ici n = (Set.Iio n)ᶜ by
          ext ω
          simp,
      measureReal_compl measurableSet_Iio, probReal_univ, hIio]
    ring
  exact
    (ENNReal.toReal_eq_toReal_iff'
      (ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp))) (by simp)).mp <|
      by simpa [Measure.real_def] using hreal

/-- The strict tail `{m | n < m}` has mass `(1 / 2)^(n + 1)`. -/
private theorem measure_Ioi (n : ℕ) :
    measure (Set.Ioi n) = (1 / 2 : ENNReal) ^ (n + 1) := by
  rw [show Set.Ioi n = Set.Ici (n + 1) by ext x; exact Nat.lt_iff_add_one_le]
  exact measure_Ici (n + 1)

/-- Every time slice of the truncated-index process is measurable for
the waiting-time filtration. -/
private theorem truncatedIndex_measurable (n : ℕ) :
    Measurable[filtration n] (fun ω : ℕ ↦ min ω n) :=
  comap_measurable _

/-- The Petersburg gain at time `n` depends only on the
truncated waiting time `min ω n`, hence is `ℱ_n`-measurable. -/
private theorem gain_stronglyMeasurable (n : ℕ) :
    StronglyMeasurable[filtration n] (gain n) := by
  -- Rewrite `Xₙ` as a function of the truncated index and compose with the comap-measurable map.
  let g : ℕ → ℝ := fun k ↦ if k < n then 1 else 1 - (2 : ℝ) ^ n
  have hg : Measurable g := measurable_of_countable g
  have hEq : gain n = g ∘ fun ω : ℕ ↦ min ω n := by
    funext ω
    simp [gain, g]
  rw [hEq]
  exact (hg.comp (truncatedIndex_measurable n)).stronglyMeasurable

/-- The Petersburg gain is strongly adapted to the truncated
waiting-time filtration. -/
private theorem gain_stronglyAdapted :
    StronglyAdapted filtration gain := by
  intro n
  exact gain_stronglyMeasurable n

/-- The first success round, viewed in `ℕ∞`, is a stopping time for the waiting-time filtration. -/
theorem isStoppingTime_stopWithTop :
    IsStoppingTime filtration stopWithTop := by
  -- Route correction: identify the stopping event as the concrete interval `Set.Iio n`.
  intro n
  have hstop :
      {ω | stopWithTop ω ≤ n} = Set.Iio n := by
    ext ω
    change ((ω + 1 : ℕ∞) ≤ (n : ℕ∞)) ↔ ω < n
    exact_mod_cast (Nat.succ_le_iff : ω + 1 ≤ n ↔ ω < n)
  have hpre :
      (fun ω : ℕ ↦ min ω n) ⁻¹' Set.Iio n = Set.Iio n := by
    ext ω
    by_cases hω : ω < n
    · simp [hω, Nat.min_eq_left (Nat.le_of_lt hω)]
    · have hle : n ≤ ω := Nat.not_lt.mp hω
      simp [hω, Nat.min_eq_right hle]
  have htarget :
      {ω | stopWithTop ω ≤ n} = (fun ω : ℕ ↦ min ω n) ⁻¹' Set.Iio n :=
    hstop.trans hpre.symm
  have hmeas :
      MeasurableSet[filtration n] ((fun ω : ℕ ↦ min ω n) ⁻¹' Set.Iio n) :=
    (truncatedIndex_measurable n) ((Set.to_countable (Set.Iio n)).measurableSet)
  exact htarget.symm ▸ hmeas

/-- The Petersburg gain starts from `0`. -/
private theorem gain_zero : gain 0 = fun _ ↦ (0 : ℝ) := by
  funext ω
  simp [gain]

/-- The geometric tail masses expressed as real measures. -/
private theorem measureReal_Ici (n : ℕ) :
    measure.real (Set.Ici n) = (1 / 2 : ℝ) ^ n := by
  rw [Measure.real_def, measure_Ici]
  norm_num

/-- The strict geometric tail masses expressed as real measures. -/
private theorem measureReal_Ioi (n : ℕ) :
    measure.real (Set.Ioi n) = (1 / 2 : ℝ) ^ (n + 1) := by
  rw [Measure.real_def, measure_Ioi]
  norm_num

/-- The lower interval `{ω | ω < n}` has mass `1 - 2^{-n}`. -/
private theorem measureReal_Iio (n : ℕ) :
    measure.real (Set.Iio n) = 1 - (1 / 2 : ℝ) ^ n := by
  have hComp : Set.Iio n = (Set.Ici n)ᶜ := by
    ext ω
    simp
  rw [hComp, measureReal_compl measurableSet_Ici, probReal_univ, measureReal_Ici]

/-- Each time slice of the Petersburg gain is integrable because
it is piecewise constant on a probability space. -/
private theorem gain_integrable (n : ℕ) :
    Integrable (gain n) measure := by
  let A : Set ℕ := Set.Iio n
  have hEq :
      gain n =
        A.piecewise (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ 1 - (2 : ℝ) ^ n) := by
    funext ω
    by_cases hω : ω < n
    · simp [gain, A, Set.piecewise, hω]
    · simp [gain, A, Set.piecewise, hω]
  have hleft :
      IntegrableOn (fun _ : ℕ ↦ (1 : ℝ)) A measure :=
    integrableOn_const (measure_ne_top measure A) (by simp)
  have hright :
      IntegrableOn (fun _ : ℕ ↦ 1 - (2 : ℝ) ^ n) Aᶜ measure :=
    integrableOn_const (measure_ne_top measure Aᶜ) (by simp)
  rw [hEq]
  exact Integrable.piecewise (measurableSet_Iio : MeasurableSet A).nullMeasurableSet hleft hright

/-- The one-step increment of the Petersburg gain is `0` before
time `n`, equals `2^n` at the atom `{n}`, and equals `-2^n` on the strict tail `{ω | n < ω}`. -/
private theorem gain_increment_eq (n : ℕ) :
    (fun ω ↦ gain (n + 1) ω - gain n ω) =
      fun ω ↦ if ω = n then (2 : ℝ) ^ n else if n < ω then -((2 : ℝ) ^ n) else 0 := by
  funext ω
  by_cases hω : ω < n
  · have hω' : ω < n + 1 := Nat.lt_succ_of_lt hω
    simp [gain, hω, hω', Nat.ne_of_lt hω, Nat.not_lt_of_ge (Nat.le_of_lt hω)]
  · by_cases hEq : ω = n
    · subst hEq
      simp [gain]
    · have hne : n ≠ ω := fun h ↦ hEq h.symm
      have hgt : n < ω := lt_of_le_of_ne (Nat.not_lt.mp hω) hne
      have hω' : ¬ ω < n + 1 := by
        exact not_lt.mpr (Nat.succ_le_of_lt hgt)
      simp [gain, hω, hω', hEq, hgt]
      ring

/-- The increment over the tail atom `Set.Ici n` has zero integral
under the geometric counterexample law. -/
private theorem integral_increment_Ici_eq_zero (n : ℕ) :
    ∫ ω in Set.Ici n,
      (gain (n + 1) ω - gain n ω) ∂measure = 0 := by
  let inc : ℕ → ℝ := fun ω ↦ gain (n + 1) ω - gain n ω
  -- Split the tail into the atom `{n}` and the strict tail `Set.Ioi n`.
  have hsplit : Set.Ici n = ({n} : Set ℕ) ∪ Set.Ioi n := by
    ext ω
    constructor
    · intro hω
      rcases Nat.eq_or_lt_of_le hω with rfl | hgt
      · exact Or.inl rfl
      · exact Or.inr hgt
    · intro hω
      rcases hω with hω | hω
      · have hEq : ω = n := by
          simpa using hω
        exact hEq.symm.le
      · exact Nat.le_of_lt hω
  have hdisj : Disjoint ({n} : Set ℕ) (Set.Ioi n) := by
    refine Set.disjoint_left.2 ?_
    intro ω hω hω'
    have hEq : ω = n := by simpa using hω
    simpa [hEq] using hω'
  have hsingle :
      ∫ ω in ({n} : Set ℕ), inc ω ∂measure =
        measure.real ({n} : Set ℕ) * (2 : ℝ) ^ n := by
    have hEq :
        ∫ ω in ({n} : Set ℕ), inc ω ∂measure =
          ∫ ω in ({n} : Set ℕ), (2 : ℝ) ^ n ∂measure := by
      refine setIntegral_congr_ae (MeasurableSet.singleton n) (Filter.Eventually.of_forall ?_)
      intro ω hω
      have : ω = n := by simpa using hω
      subst this
      simp [inc, gain]
    rw [hEq]
    simpa [smul_eq_mul, mul_comm] using
      (setIntegral_const ((2 : ℝ) ^ n) :
        ∫ ω in ({n} : Set ℕ), (2 : ℝ) ^ n ∂measure =
          measure.real ({n} : Set ℕ) • (2 : ℝ) ^ n)
  have htail :
      ∫ ω in Set.Ioi n, inc ω ∂measure =
        measure.real (Set.Ioi n) * (-((2 : ℝ) ^ n)) := by
    have hEq :
        ∫ ω in Set.Ioi n, inc ω ∂measure =
          ∫ ω in Set.Ioi n, -((2 : ℝ) ^ n) ∂measure := by
      refine setIntegral_congr_ae measurableSet_Ioi (Filter.Eventually.of_forall ?_)
      intro ω hω
      have hgt : n < ω := by simpa using hω
      have hne : ω ≠ n := ne_of_gt hgt
      simp [inc, gain_increment_eq, hne, hgt]
    rw [hEq]
    simpa [smul_eq_mul, mul_comm] using
      (setIntegral_const (-((2 : ℝ) ^ n)) :
        ∫ ω in Set.Ioi n, -((2 : ℝ) ^ n) ∂measure =
          measure.real (Set.Ioi n) • (-((2 : ℝ) ^ n)))
  calc
    ∫ ω in Set.Ici n, inc ω ∂measure =
            ∫ ω in ({n} : Set ℕ), inc ω ∂measure +
              ∫ ω in Set.Ioi n, inc ω ∂measure := by
            rw [hsplit]
            exact setIntegral_union hdisj measurableSet_Ioi
              (((gain_integrable (n + 1)).sub
                (gain_integrable n)).integrableOn)
              ((gain_integrable (n + 1)).sub
                (gain_integrable n)).integrableOn
    _ = measure.real ({n} : Set ℕ) * (2 : ℝ) ^ n +
          measure.real (Set.Ioi n) * (-((2 : ℝ) ^ n)) := by
            rw [hsingle, htail]
    _ = 0 := by
          rw [measureReal_singleton, measureReal_Ioi]
          ring

/-- Every one-step increment has conditional expectation `0` with
respect to the current waiting-time filtration level. -/
private theorem condExp_increment_ae_eq_zero (n : ℕ) :
    measure[fun ω ↦ gain (n + 1) ω - gain n ω
      | filtration n] =ᵐ[measure] 0 := by
  let inc : ℕ → ℝ := fun ω ↦ gain (n + 1) ω - gain n ω
  have hinc_int : Integrable inc measure := by
    exact (gain_integrable (n + 1)).sub (gain_integrable n)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (filtration.le n) hinc_int ?_ ?_
    (stronglyMeasurable_zero.aestronglyMeasurable)).symm
  · intro s hs hμs
    exact integrableOn_const hμs.ne (by simp)
  · intro s hs hμs
    obtain ⟨t, ht, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hs
    by_cases hn : n ∈ t
    · have hsplit :
          (fun ω : ℕ ↦ min ω n) ⁻¹' t =
            ((fun ω : ℕ ↦ min ω n) ⁻¹' t ∩ Set.Iio n) ∪ Set.Ici n := by
        ext ω
        by_cases hω : ω < n
        · simp [hω]
        · have hle : n ≤ ω := Nat.not_lt.mp hω
          have hmin : min ω n = n := Nat.min_eq_right hle
          simp [hω, hle, hn]
      have hdisj :
          Disjoint (((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n) (Set.Ici n) := by
        rw [Set.disjoint_left]
        intro ω hω hω'
        exact Nat.not_lt_of_le hω' hω.2
      have hsmall_meas :
          MeasurableSet (((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n) :=
        (Set.to_countable _).measurableSet
      have hsmall_zero :
          ∫ ω in ((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n, inc ω ∂measure = 0 := by
        have hEq :
            ∫ ω in ((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n, inc ω ∂measure =
              ∫ ω in ((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n, (0 : ℝ) ∂measure := by
          refine setIntegral_congr_ae hsmall_meas (Filter.Eventually.of_forall ?_)
          intro ω hω
          simp [inc, gain_increment_eq, Nat.ne_of_lt hω.2,
            Nat.not_lt_of_ge (Nat.le_of_lt hω.2)]
        simpa using hEq
      have hinc_zero :
        ∫ ω in (fun ω : ℕ ↦ min ω n) ⁻¹' t, inc ω ∂measure =
            0 := by
          have hsmall_inter :
              ((((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n) ∪ Set.Ici n) ∩ Set.Iio n =
                ((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n := by
            ext ω
            constructor
            · intro hω
              rcases hω with ⟨hω, hlt⟩
              rcases hω with hω | hω
              · exact hω
              · exact False.elim (Nat.not_lt_of_le hω hlt)
            · intro hω
              exact ⟨Or.inl hω, hω.2⟩
          calc
            ∫ ω in (fun ω : ℕ ↦ min ω n) ⁻¹' t, inc ω ∂measure =
                ∫ ω in ((fun ω : ℕ ↦ min ω n) ⁻¹' t) ∩ Set.Iio n, inc ω ∂measure +
                  ∫ ω in Set.Ici n, inc ω ∂measure := by
                    rw [hsplit]
                    rw [hsmall_inter]
                    exact
                      setIntegral_union hdisj measurableSet_Ici
                        hinc_int.integrableOn hinc_int.integrableOn
            _ = 0 + 0 := by rw [hsmall_zero, integral_increment_Ici_eq_zero]
            _ = 0 := by ring
      simpa using hinc_zero.symm
    · have hsubset :
          (fun ω : ℕ ↦ min ω n) ⁻¹' t ⊆ Set.Iio n := by
        intro ω hω
        by_contra hnot
        have hle : n ≤ ω := Nat.not_lt.mp hnot
        have hmin : min ω n = n := Nat.min_eq_right hle
        exact hn (by simpa [hmin] using hω)
      have hsmall_meas : MeasurableSet ((fun ω : ℕ ↦ min ω n) ⁻¹' t) :=
        (Set.to_countable _).measurableSet
      have hEq :
          ∫ ω in (fun ω : ℕ ↦ min ω n) ⁻¹' t, inc ω ∂measure =
            ∫ ω in (fun ω : ℕ ↦ min ω n) ⁻¹' t, (0 : ℝ) ∂measure := by
        refine setIntegral_congr_ae hsmall_meas (Filter.Eventually.of_forall ?_)
        intro ω hω
        have hlt : ω < n := hsubset hω
        simp [inc, gain_increment_eq, Nat.ne_of_lt hlt,
          Nat.not_lt_of_ge (Nat.le_of_lt hlt)]
      simpa using hEq.symm

/-- The Petersburg gain is a martingale for the fair geometric law and the waiting-time filtration. -/
theorem martingale_gain :
    Martingale gain filtration measure := by
  exact martingale_of_condExp_sub_eq_zero_nat gain_stronglyAdapted
    gain_integrable condExp_increment_ae_eq_zero

/-- Every deterministic slice of the Petersburg gain is square-integrable under the fair geometric law. -/
theorem integrable_gain_sq
    (n : ℕ) :
    Integrable (fun ω ↦ (gain n ω) ^ 2) measure := by
  let A : Set ℕ := Set.Iio n
  have hEq :
      (fun ω ↦ (gain n ω) ^ 2) =
        A.piecewise (fun _ : ℕ ↦ (1 : ℝ)) (fun _ ↦ (1 - (2 : ℝ) ^ n) ^ 2) := by
    funext ω
    by_cases hω : ω < n
    · simp [gain, A, Set.piecewise, hω]
    · simp [gain, A, Set.piecewise, hω]
  have hleft :
      IntegrableOn (fun _ : ℕ ↦ (1 : ℝ)) A measure :=
    integrableOn_const (measure_ne_top measure A) (by simp)
  have hright :
      IntegrableOn (fun _ : ℕ ↦ (1 - (2 : ℝ) ^ n) ^ 2) Aᶜ measure :=
    integrableOn_const (measure_ne_top measure Aᶜ) (by simp)
  rw [hEq]
  exact Integrable.piecewise (measurableSet_Iio : MeasurableSet A).nullMeasurableSet hleft hright

/-- Squaring the increment size `2^n` gives the normalized power
`4^n`. -/
private theorem twoPow_sq (n : ℕ) :
    (((2 : ℝ) ^ n) ^ 2) = (4 : ℝ) ^ n := by
  calc
    (((2 : ℝ) ^ n) ^ 2) = (2 : ℝ) ^ (n * 2) := by
      rw [← pow_mul]
    _ = (2 : ℝ) ^ (2 * n) := by
      rw [Nat.mul_comm]
    _ = (((2 : ℝ) ^ 2) ^ n) := by
      rw [pow_mul]
    _ = (4 : ℝ) ^ n := by
      norm_num

/-- The squared one-step increment is the deterministic tail indicator
`(4^n) 𝟙_{Set.Ici n}`. -/
private theorem sq_increment_eq (n : ℕ) :
    (fun ω ↦ (gain (n + 1) ω - gain n ω) ^ 2) =
      Set.indicator (Set.Ici n) (fun _ : ℕ ↦ (4 : ℝ) ^ n) := by
  funext ω
  by_cases hω : ω < n
  · have hnot : ¬ n ≤ ω := Nat.not_le.mpr hω
    have hω' : ω < n + 1 := Nat.lt_succ_of_lt hω
    simp [gain, hω, hω', hnot, Set.indicator, Set.mem_Ici]
  · have hle : n ≤ ω := Nat.not_lt.mp hω
    by_cases hEq : ω = n
    · -- On the atom `{n}`, the increment equals `2^n`, so its square is `4^n`.
      have hsquare :
          (gain (n + 1) ω - gain n ω) ^ 2 = (4 : ℝ) ^ n := by
        subst hEq
        simp [gain, twoPow_sq]
      simpa [Set.indicator, Set.mem_Ici, hEq] using hsquare
    · have hgt : n < ω := lt_of_le_of_ne hle (fun h ↦ hEq h.symm)
      -- On the strict tail, the increment is `-2^n`, whose square is again `4^n`.
      have hinc :
          gain (n + 1) ω - gain n ω = -((2 : ℝ) ^ n) := by
        have hne : ω ≠ n := ne_of_gt hgt
        simpa [hne, hgt] using congrFun (gain_increment_eq n) ω
      have hsquare : (-((2 : ℝ) ^ n)) ^ 2 = (4 : ℝ) ^ n := by
        calc
          (-((2 : ℝ) ^ n)) ^ 2 = (((2 : ℝ) ^ n) ^ 2) := by
            ring
          _ = (4 : ℝ) ^ n := twoPow_sq n
      rw [hinc]
      simpa [Set.indicator, Set.mem_Ici, hle] using hsquare

/-- The conditional expectation of the squared increment is the same
tail indicator because that increment square is already `ℱ_n`-measurable. -/
private theorem condExp_sq_increment_eq (n : ℕ) :
    measure[
      (fun ω ↦ (gain (n + 1) ω - gain n ω) ^ 2)
      | filtration n] =
      Set.indicator (Set.Ici n) (fun _ : ℕ ↦ (4 : ℝ) ^ n) := by
  let g : ℕ → ℝ := Set.indicator (Set.Ici n) (fun _ : ℕ ↦ (4 : ℝ) ^ n)
  have hg_meas : StronglyMeasurable[filtration n] g := by
    let h : ℕ → ℝ := fun k ↦ if k = n then (4 : ℝ) ^ n else 0
    have hh : Measurable h := measurable_of_countable h
    have hg_eq : g = h ∘ fun ω : ℕ ↦ min ω n := by
      funext ω
      by_cases hω : ω < n
      · have hne : min ω n ≠ n := by
          simp [Nat.min_eq_left hω.le, hω.ne]
        simp [g, h, Set.mem_Ici, Nat.not_le.mpr hω, hne]
      · have hle : n ≤ ω := Nat.not_lt.mp hω
        have hmin : min ω n = n := Nat.min_eq_right hle
        simp [g, h, Set.mem_Ici, hle]
    rw [hg_eq]
    exact (hh.comp (truncatedIndex_measurable n)).stronglyMeasurable
  have hg_int : Integrable g measure := by
    exact (integrable_const ((4 : ℝ) ^ n)).indicator measurableSet_Ici
  rw [sq_increment_eq n]
  simpa [g] using
    (condExp_of_stronglyMeasurable (filtration.le n) hg_meas hg_int)

/-- The deterministic-time square variation of the Petersburg gain is
the finite sum of the tail indicators `4^i 𝟙_{Set.Ici i}`. -/
private theorem squareVariation_eq_sum_powers (n ω : ℕ) :
    (⟨gain⟩[filtration, measure]) n ω =
      ∑ i ∈ Finset.range n, if i ≤ ω then (4 : ℝ) ^ i else 0 := by
  have hsq_ae :=
    squareVariation_eq_sum_condExp_sq_increment
      martingale_gain integrable_gain_sq n
  have hsq :=
    (ae_iff_of_countable.mp hsq_ae) ω <| by
      rw [measure_singleton]
      exact pow_ne_zero _ (by norm_num)
  refine hsq.trans ?_
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [congrFun (condExp_sq_increment_eq i) ω]
  by_cases hle : i ≤ ω
  · simp [Set.indicator, Set.mem_Ici, hle]
  · simp [Set.indicator, Set.mem_Ici, hle]

/-- Stopping the Petersburg gain at `τ(ω) = ω + 1` yields the
constant terminal value `1`. -/
theorem stoppedValue_gain_eq_one :
    stoppedValue gain stopWithTop = fun _ ↦ (1 : ℝ) := by
  funext ω
  have hEval :
      stoppedValue gain stopWithTop ω =
        gain (stop ω) ω := by
    exact
      congrFun
        (stoppedValue_coe_eq_eval gain stop) ω
  rw [hEval]
  simp [stop, gain]

/-- The stopped square variation at `τ(ω) = ω + 1` is the finite
geometric sum `∑_{i=0}^{ω} 4^i`. -/
theorem stoppedSquareVariation_eq_sum_powers (ω : ℕ) :
    stoppedValue
      (⟨gain⟩[filtration, measure])
      stopWithTop ω =
      ∑ i ∈ Finset.range (ω + 1), (4 : ℝ) ^ i := by
  have hEval :
      stoppedValue
        (⟨gain⟩[filtration, measure])
        stopWithTop ω =
        (⟨gain⟩[filtration, measure])
          (stop ω) ω := by
    exact
      congrFun
        (stoppedValue_coe_eq_eval
          (⟨gain⟩[filtration, measure])
          stop) ω
  rw [hEval, stop, squareVariation_eq_sum_powers]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ ω := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  simp [hi_le]

/-- The square variation of the Petersburg gain at the first success has infinite extended expectation. -/
theorem lintegral_stoppedSquareVariation_eq_top :
    (∫⁻ ω, ENNReal.ofReal
        (stoppedValue
          (⟨gain⟩[filtration, measure])
          stopWithTop ω) ∂measure) = ∞ := by
  let f : ℕ → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal
      (stoppedValue
        (⟨gain⟩[filtration, measure])
        stopWithTop ω)
  have hlower :
      ∀ ω, (1 / 2 : ENNReal) ≤ f ω * measure {ω} := by
    intro ω
    -- Compare each atom against the last summand in the stopped square variation.
    have hstop_nonneg :
        0 ≤
          stoppedValue
            (⟨gain⟩[filtration, measure])
            stopWithTop ω := by
      rw [stoppedSquareVariation_eq_sum_powers]
      exact Finset.sum_nonneg fun i hi ↦ by positivity
    have hstop_ge :
        (4 : ℝ) ^ ω ≤
          stoppedValue
            (⟨gain⟩[filtration, measure])
            stopWithTop ω := by
      calc
        (4 : ℝ) ^ ω ≤ ∑ i ∈ Finset.range (ω + 1), (4 : ℝ) ^ i := by
          apply Finset.single_le_sum
          · intro i hi
            positivity
          · simp
        _ = stoppedValue
              (⟨gain⟩[filtration, measure])
              stopWithTop ω := by
              symm
              exact stoppedSquareVariation_eq_sum_powers ω
    have hreal :
        (1 / 2 : ℝ) ≤
          stoppedValue
            (⟨gain⟩[filtration, measure])
            stopWithTop ω *
              (1 / 2 : ℝ) ^ (ω + 1) := by
      calc
        (1 / 2 : ℝ) ≤ (4 : ℝ) ^ ω * (1 / 2 : ℝ) ^ (ω + 1) := by
          calc
            (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := by ring
            _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ ω := by
                  gcongr
                  exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
            _ = (4 : ℝ) ^ ω * (1 / 2 : ℝ) ^ (ω + 1) := by
                  rw [pow_add, pow_one, ← mul_assoc, ← mul_pow]
                  ring_nf
        _ ≤
            stoppedValue
                (⟨gain⟩[filtration, measure])
                stopWithTop ω *
              (1 / 2 : ℝ) ^ (ω + 1) := by
                gcongr
    have hmass :
        measure {ω} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (ω + 1)) := by
      rw [measure_singleton]
      simpa using
        (ENNReal.ofReal_pow (show 0 ≤ (1 / 2 : ℝ) by norm_num) (ω + 1)).symm
    have hEq :
        f ω * measure {ω} =
            ENNReal.ofReal
              (stoppedValue
                  (⟨gain⟩[filtration, measure])
                  stopWithTop ω *
                (1 / 2 : ℝ) ^ (ω + 1)) := by
      rw [show f ω =
          ENNReal.ofReal
            (stoppedValue
              (⟨gain⟩[filtration, measure])
              stopWithTop ω) by rfl]
      rw [hmass, ← ENNReal.ofReal_mul hstop_nonneg]
    rw [hEq]
    simpa using ENNReal.ofReal_le_ofReal hreal
  calc
    ∫⁻ ω, f ω ∂measure = ∑' ω, f ω * measure {ω} := by
      simpa [f] using (lintegral_countable' f : ∫⁻ ω, f ω ∂measure =
        ∑' ω, f ω * measure {ω})
    _ = ∞ := by
      apply top_unique
      calc
        ∞ = ∑' _ : ℕ, (1 / 2 : ENNReal) := by
              exact
                (ENNReal.tsum_const_eq_top_of_ne_zero
                  (show (1 / 2 : ENNReal) ≠ 0 by simp)).symm
        _ ≤ ∑' ω, f ω * measure {ω} := ENNReal.tsum_le_tsum hlower

/-- At the first success, the extended second moment of the centered Petersburg gain differs
from the extended expectation of its stopped square variation. -/
theorem lintegral_stopped_sq_sub_ne_squareVariation :
    (∫⁻ ω, ENNReal.ofReal
      ((stoppedValue gain stopWithTop ω -
          gain 0 ω) ^ 2) ∂measure) ≠
      ∫⁻ ω, ENNReal.ofReal
        (stoppedValue
          (⟨gain⟩[filtration, measure])
          stopWithTop ω) ∂measure := by
  have hLeft :
      (∫⁻ ω, ENNReal.ofReal
        ((stoppedValue gain stopWithTop ω -
            gain 0 ω) ^ 2) ∂measure) = 1 := by
    -- Normalize the stopped increment to the constant value `1`.
    simp [stoppedValue_gain_eq_one, gain_zero]
  -- Compare the finite stopped second moment with the already computed infinite square-variation
  -- expectation.
  rw [hLeft, lintegral_stoppedSquareVariation_eq_top]
  simp

/-- The mean Petersburg gain at the first success differs from its initial mean. -/
theorem integral_stoppedValue_ne_initial :
    measure[stoppedValue gain stopWithTop] ≠
      measure[gain 0] := by
  have hStopped :
      measure[
          stoppedValue gain stopWithTop] = 1 := by
    -- The stopped Petersburg gain is the constant function `1`.
    simp [stoppedValue_gain_eq_one]
  have hInitial : measure[gain 0] = 0 := by
    -- The initial process value is the constant function `0`.
    simp [gain_zero]
  rw [hStopped, hInitial]
  norm_num

universe u

/-- The complement `1 - gain n ω` of the Petersburg gain is zero after the first success
and equals `2^n` while still waiting. -/
@[expose] def complement : ℕ → ℕ → ℝ :=
  fun n ω ↦ 1 - gain n ω

/-- The complement of the Petersburg gain is a martingale for the fair geometric law and the
waiting-time filtration. -/
theorem martingale_complement :
    Martingale complement filtration measure := by
  -- Subtract the gain from the constant-one martingale.
  simpa [complement] using!
    (martingale_const filtration measure (1 : ℝ)).sub
      martingale_gain

/-- The complement of the Petersburg gain is nonnegative at every time and sample. -/
private theorem complement_nonneg :
    0 ≤ complement := by
  intro n ω
  by_cases hω : ω < n
  · simp [complement, gain, hω]
  · simp [complement, gain, hω]

/-- The complement of the Petersburg gain has expectation one at every deterministic time. -/
private theorem integral_complement (n : ℕ) :
    measure[complement n] = 1 := by
  have hExpZero : measure[gain n] = 0 := by
    rw [← martingale_expectation_eq martingale_gain (Nat.zero_le n)]
    simp [gain]
  have hIntegral :
      measure[complement n] =
        measure[(fun _ : ℕ ↦ (1 : ℝ))] -
          measure[gain n] := by
    -- Rewrite the complement as a difference and apply linearity of expectation.
    simpa [complement] using
      (integral_sub' (integrable_const (1 : ℝ))
        (martingale_gain.integrable n))
  rw [hIntegral, hExpZero]
  simp

/-- Along each waiting-time path the complement is eventually zero and hence converges to zero. -/
private theorem complement_tendsto_zero (ω : ℕ) :
    Tendsto (fun n ↦ complement n ω) atTop (𝓝 (0 : ℝ)) := by
  -- For fixed `ω`, the process is exactly `0` once `n > ω`.
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop ω] with n hn
  simp [complement, gain, hn]

/-- Under the fair geometric law, the complement converges almost surely to zero. -/
private theorem complement_ae_tendsto_zero :
    ∀ᵐ ω ∂measure,
      Tendsto (fun n ↦ complement n ω) atTop (𝓝 (0 : ℝ)) := by
  exact Filter.Eventually.of_forall complement_tendsto_zero

/-- The pushforward of the fair geometric measure along `ULift.up`. -/
@[expose] noncomputable def liftedMeasure : Measure (ULift.{u} ℕ) :=
  measure.map ULift.up

/-- The pushforward of the fair geometric law to `ULift ℕ` is a probability measure. -/
instance isProbabilityMeasure_liftedMeasure :
    IsProbabilityMeasure liftedMeasure.{u} := by
  change IsProbabilityMeasure (measure.map ULift.up)
  infer_instance

/-- The lifted waiting-time filtration reveals the truncated index `min (ULift.down ω) n`
at time `n`. -/
@[expose] noncomputable def liftedFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ULift.{u} ℕ)) :=
  { seq := fun n ↦ MeasurableSpace.comap ULift.down (filtration n)
    mono' := by
      intro n m hnm s hs
      rcases MeasurableSpace.measurableSet_comap.1 hs with ⟨t, ht, rfl⟩
      exact MeasurableSpace.measurableSet_comap.2 ⟨t, filtration.mono hnm t ht, rfl⟩
    le' := by
      intro n s hs
      rcases MeasurableSpace.measurableSet_comap.1 hs with ⟨t, ht, rfl⟩
      exact measurable_down (filtration.le n t ht) }

/-- The Petersburg gain on the lifted waiting-time space, evaluated at `ULift.down ω`. -/
@[expose] def liftedGain : ℕ → ULift.{u} ℕ → ℝ :=
  fun n ω ↦ gain n (ULift.down ω)

/-- The complement of the Petersburg gain evaluated on the waiting time `ULift.down ω`. -/
@[expose] def liftedComplement : ℕ → ULift.{u} ℕ → ℝ :=
  fun n ω ↦ complement n (ULift.down ω)

/-- Each lifted complement slice is strongly measurable for the corresponding lifted
filtration level. -/
private theorem stronglyMeasurable_liftedComplement (n : ℕ) :
    StronglyMeasurable[liftedFiltration.{u} n] (liftedComplement n) := by
  have hdown :
      @Measurable (ULift.{u} ℕ) ℕ (liftedFiltration n) (filtration n)
        ULift.down := by
    change @Measurable (ULift.{u} ℕ) ℕ
      (MeasurableSpace.comap ULift.down (filtration n))
      (filtration n) ULift.down
    exact comap_measurable ULift.down
  simpa [liftedComplement] using!
    (martingale_complement.stronglyMeasurable n).comp_measurable hdown

/-- The lifted complement is strongly adapted to the lifted waiting-time filtration. -/
private theorem stronglyAdapted_liftedComplement :
    StronglyAdapted liftedFiltration.{u} liftedComplement := by
  intro n
  exact stronglyMeasurable_liftedComplement n

/-- Each slice of the lifted complement is integrable under the lifted geometric measure. -/
private theorem integrable_liftedComplement (n : ℕ) :
    Integrable (liftedComplement n) liftedMeasure.{u} := by
  let A : Set (ULift.{u} ℕ) := {ω | ULift.down ω < n}
  have hEq :
      liftedComplement n =
        A.piecewise (fun _ : ULift.{u} ℕ ↦ (0 : ℝ)) (fun _ ↦ (2 : ℝ) ^ n) := by
    funext ω
    by_cases hω : ULift.down ω < n
    · simp [liftedComplement, complement, gain, A,
        Set.piecewise, hω]
    · simp [liftedComplement, complement, gain, A,
        Set.piecewise, hω]
  have hleft :
      IntegrableOn (fun _ : ULift.{u} ℕ ↦ (0 : ℝ)) A liftedMeasure :=
    integrableOn_const (measure_ne_top liftedMeasure A) (by simp)
  have hright :
      IntegrableOn (fun _ : ULift.{u} ℕ ↦ (2 : ℝ) ^ n) Aᶜ liftedMeasure :=
    integrableOn_const (measure_ne_top liftedMeasure Aᶜ) (by simp)
  rw [hEq]
  have hA : MeasurableSet A := measurable_down (measurableSet_Iio (a := n))
  exact Integrable.piecewise hA.nullMeasurableSet hleft hright

/-- The lifted complement is a martingale for the lifted geometric measure and filtration. -/
private theorem martingale_liftedComplement :
    Martingale liftedComplement liftedFiltration liftedMeasure.{u} := by
  -- Transport the deterministic-time set-integral martingale identity along `ULift`.
  refine martingale_of_setIntegral_eq_succ stronglyAdapted_liftedComplement
    integrable_liftedComplement ?_
  intro n s hs
  rcases MeasurableSpace.measurableSet_comap.1 hs with ⟨t, ht, rfl⟩
  calc
    ∫ ω in ULift.down ⁻¹' t, liftedComplement n ω ∂liftedMeasure =
        ∫ x in t, complement n x ∂measure := by
          simpa [liftedMeasure, liftedComplement] using!
            (setIntegral_map_equiv (μ := measure) MeasurableEquiv.ulift.symm
              (liftedComplement n) (ULift.down ⁻¹' t))
    _ = ∫ x in t, complement (n + 1) x ∂measure := by
          simpa using
            (martingale_complement.setIntegral_eq (Nat.le_succ n) ht)
    _ = ∫ ω in ULift.down ⁻¹' t, liftedComplement (n + 1) ω
          ∂liftedMeasure := by
          simpa [liftedMeasure, liftedComplement] using!
            (setIntegral_map_equiv (μ := measure) MeasurableEquiv.ulift.symm
              (liftedComplement (n + 1)) (ULift.down ⁻¹' t)).symm

/-- The lifted Petersburg gain is a martingale under the lifted geometric law and filtration. -/
theorem martingale_liftedGain :
    Martingale liftedGain liftedFiltration liftedMeasure.{u} := by
  have hGain : (fun (_ : ℕ) (_ : ULift.{u} ℕ) ↦ (1 : ℝ)) - liftedComplement = liftedGain := by
    funext n ω
    simp [Pi.sub_apply, liftedComplement, complement, liftedGain]
  rw [← hGain]
  exact (martingale_const liftedFiltration liftedMeasure (1 : ℝ)).sub
    martingale_liftedComplement

/-- Every time slice of the lifted Petersburg gain is square-integrable under the lifted
geometric law. -/
theorem integrable_liftedGain_sq (n : ℕ) :
    Integrable (fun ω ↦ (liftedGain n ω) ^ 2) liftedMeasure.{u} := by
  exact (integrable_map_equiv (μ := measure) MeasurableEquiv.ulift.symm
    (fun ω : ULift.{u} ℕ ↦ (liftedGain n ω) ^ 2)).2 (integrable_gain_sq n)

/-- The lifted complement is nonnegative at every time and sample. -/
private theorem liftedComplement_nonneg :
    0 ≤ liftedComplement.{u} := by
  intro n ω
  simpa [liftedComplement] using
    complement_nonneg n (ULift.down ω)

/-- Every deterministic slice of the lifted complement has expectation one. -/
private theorem integral_liftedComplement (n : ℕ) :
    liftedMeasure.{u}[liftedComplement n] = 1 := by
  have hIntegral :
      ∫ ω, liftedComplement n ω ∂liftedMeasure =
        ∫ x, complement n x ∂measure := by
    simpa [liftedMeasure, liftedComplement] using!
      (integral_map_equiv (μ := measure) MeasurableEquiv.ulift.symm
        (liftedComplement.{u} n))
  have hExpectation :
      ∫ ω, liftedComplement n ω ∂liftedMeasure = 1 :=
    hIntegral.trans (integral_complement n)
  simpa using hExpectation

/-- The lifted complement converges to zero on every sample path. -/
private theorem liftedComplement_tendsto_zero (ω : ULift.{u} ℕ) :
    Tendsto (fun n ↦ liftedComplement n ω) atTop (𝓝 (0 : ℝ)) := by
  simpa [liftedComplement] using
    complement_tendsto_zero (ULift.down ω)

/-- The lifted complement converges almost surely to zero under the lifted geometric measure. -/
private theorem liftedComplement_ae_tendsto_zero :
    ∀ᵐ ω ∂liftedMeasure.{u},
      Tendsto (fun n ↦ liftedComplement n ω) atTop (𝓝 (0 : ℝ)) := by
  exact Filter.Eventually.of_forall liftedComplement_tendsto_zero

/-- In every universe there is a filtered probability space carrying a pointwise nonnegative
real martingale with expectation one at every time and almost-sure limit zero. -/
theorem exists_nonneg_martingale_integral_one_ae_tendsto_zero :
    ∃ (Ω : Type u) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ),
        Martingale X ℱ μ ∧
          0 ≤ X ∧
          (∀ n, μ[X n] = 1) ∧
          ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (0 : ℝ)) := by
  refine ⟨ULift.{u} ℕ, inferInstance, liftedMeasure, inferInstance,
    liftedFiltration, liftedComplement, ?_⟩
  refine ⟨martingale_liftedComplement, liftedComplement_nonneg, ?_⟩
  exact ⟨integral_liftedComplement,
    liftedComplement_ae_tendsto_zero⟩

/-- The lifted upper tail `{ω | n ≤ ω.down}` has mass `(1 / 2)^n`. -/
private theorem liftedMeasure_Ici (n : ℕ) :
    liftedMeasure.{u} {ω : ULift.{u} ℕ | n ≤ ULift.down ω} = (1 / 2 : ENNReal) ^ n := by
  -- Push the tail event back to `ℕ` along `ULift.up`.
  rw [liftedMeasure, Measure.map_apply measurable_up]
  · simpa using! measure_Ici n
  · exact measurable_down measurableSet_Ici

/-- The lifted tail masses expressed as real-valued measures. -/
private theorem liftedMeasureReal_Ici (n : ℕ) :
    liftedMeasure.real {ω : ULift.{u} ℕ | n ≤ ULift.down ω} = (1 / 2 : ℝ) ^ n := by
  rw [Measure.real_def, liftedMeasure_Ici]
  norm_num

/-- Along every sample path the lifted process is eventually constant
equal to `1`. -/
private theorem liftedGain_tendsto_one (ω : ULift.{u} ℕ) :
    Tendsto (fun n ↦ liftedGain n ω) atTop (𝓝 (1 : ℝ)) := by
  have hEventually :
      (fun n ↦ liftedGain n ω) =ᶠ[atTop] fun _ : ℕ ↦ (1 : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨ULift.down ω + 1, ?_⟩
    intro n hn
    have hlt : ULift.down ω < n := lt_of_lt_of_le (Nat.lt_succ_self _) hn
    simp [liftedGain, gain, hlt]
  -- After time `ULift.down ω + 1`, the path has stabilized at the constant value `1`.
  exact Tendsto.congr' hEventually.symm (show Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (1 : ℝ)) from
    tendsto_const_nhds)

/-- The absolute difference `|Xₙ - 1|` is the tail indicator
`2^n 𝟙_{ω.down ≥ n}`. -/
private theorem liftedGain_norm_sub_one_eq_indicator (n : ℕ) :
    (fun ω ↦ ‖liftedGain n ω - 1‖) =
      Set.indicator {ω : ULift.{u} ℕ | n ≤ ULift.down ω} (fun _ : ULift.{u} ℕ ↦ (2 : ℝ) ^ n) := by
  funext ω
  by_cases hω : ULift.down ω < n
  · have hnot : ¬ n ≤ ULift.down ω := Nat.not_le.mpr hω
    have hvalue : liftedGain n ω - 1 = 0 := by
      simp [liftedGain, gain, hω]
    rw [hvalue]
    simp [Set.indicator, Set.mem_setOf_eq, hnot]
  · have hle : n ≤ ULift.down ω := Nat.not_lt.mp hω
    have hvalue : liftedGain n ω - 1 = -((2 : ℝ) ^ n) := by
      simp [liftedGain, gain, hω]
    rw [hvalue]
    simp [Set.indicator, Set.mem_setOf_eq, hle]

/-- The `L¹` norm of `Xₙ - 1` is exactly `1`. -/
private theorem liftedGain_sub_one_eLpNorm_one (n : ℕ) :
    eLpNorm (fun ω ↦ liftedGain n ω - 1) 1 liftedMeasure.{u} = 1 := by
  have hInt :
      Integrable (fun ω ↦ liftedGain n ω - 1) liftedMeasure.{u} := by
    have hconst : Integrable (fun _ : ULift.{u} ℕ ↦ (1 : ℝ)) liftedMeasure.{u} :=
      integrable_const 1
    exact (martingale_liftedGain.integrable n).sub hconst
  -- Rewrite the `L¹` seminorm as the integral of the absolute value and evaluate it on the tail.
  calc
    eLpNorm (fun ω ↦ liftedGain n ω - 1) 1 liftedMeasure.{u} =
        ENNReal.ofReal (∫ ω, ‖liftedGain n ω - 1‖ ∂liftedMeasure.{u}) := by
          rw [eLpNorm_one_eq_lintegral_enorm]
          exact (ofReal_integral_norm_eq_lintegral_enorm hInt).symm
    _ = ENNReal.ofReal
          (liftedMeasure.real {ω : ULift.{u} ℕ | n ≤ ULift.down ω} * (2 : ℝ) ^ n) := by
          refine congrArg ENNReal.ofReal ?_
          rw [liftedGain_norm_sub_one_eq_indicator]
          have hSet : {ω : ULift.{u} ℕ | n ≤ ULift.down ω} = ULift.down ⁻¹' Set.Ici n := by
            ext ω
            simp [Set.mem_Ici]
          rw [hSet]
          rw [integral_indicator_const ((2 : ℝ) ^ n) (measurable_down measurableSet_Ici)
            (μ := liftedMeasure.{u})]
          rw [smul_eq_mul]
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by
          rw [liftedMeasureReal_Ici]
    _ = 1 := by
          have hpow : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
            rw [← mul_pow]
            norm_num
          rw [hpow]
          norm_num

/-- The lifted process is uniformly bounded in `L¹` by `2`. -/
private theorem liftedGain_eLpNorm_one_le_two (n : ℕ) :
    eLpNorm (liftedGain n) 1 liftedMeasure.{u} ≤ 2 := by
  have hMeasSub :
      AEStronglyMeasurable (fun ω ↦ liftedGain n ω - 1) liftedMeasure.{u} :=
    (martingale_liftedGain.integrable n).aestronglyMeasurable.sub aestronglyMeasurable_const
  have hMeasConst :
      AEStronglyMeasurable (fun _ : ULift.{u} ℕ ↦ (1 : ℝ)) liftedMeasure.{u} :=
    aestronglyMeasurable_const
  -- Bound `‖Xₙ‖₁` by the triangle inequality around the constant limit candidate `1`.
  calc
    eLpNorm (liftedGain n) 1 liftedMeasure.{u} =
        eLpNorm ((fun ω ↦ liftedGain n ω - 1) + fun _ : ULift.{u} ℕ ↦ (1 : ℝ))
          1 liftedMeasure.{u} := by
            refine eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
            change liftedGain n ω = (liftedGain n ω - 1) + 1
            ring
    _ ≤ eLpNorm (fun ω ↦ liftedGain n ω - 1) 1 liftedMeasure.{u} +
          eLpNorm (fun _ : ULift.{u} ℕ ↦ (1 : ℝ)) 1 liftedMeasure.{u} := by
            exact eLpNorm_add_le hMeasSub hMeasConst le_rfl
    _ = 1 + 1 := by
          rw [liftedGain_sub_one_eLpNorm_one]
          simp [eLpNorm_one_eq_lintegral_enorm]
    _ = 2 := by norm_num

/-- Squaring `Xₙ - 1` produces the tail indicator `4^n
𝟙_{ω.down ≥ n}`. -/
private theorem liftedGain_sub_one_sq_eq_indicator (n : ℕ) :
    (fun ω ↦ (liftedGain n ω - 1) ^ 2) =
      Set.indicator {ω : ULift.{u} ℕ | n ≤ ULift.down ω} (fun _ : ULift.{u} ℕ ↦ (4 : ℝ) ^ n) := by
  funext ω
  by_cases hω : ULift.down ω < n
  · have hnot : ¬ n ≤ ULift.down ω := Nat.not_le.mpr hω
    have hvalue : liftedGain n ω - 1 = 0 := by
      simp [liftedGain, gain, hω]
    rw [hvalue]
    simp [Set.indicator, Set.mem_setOf_eq, hnot]
  · have hle : n ≤ ULift.down ω := Nat.not_lt.mp hω
    have hvalue : liftedGain n ω - 1 = -((2 : ℝ) ^ n) := by
      simp [liftedGain, gain, hω]
    rw [hvalue]
    have hsquare : (-((2 : ℝ) ^ n)) ^ 2 = (4 : ℝ) ^ n := by
      calc
        (-((2 : ℝ) ^ n)) ^ 2 = (((2 : ℝ) ^ n) ^ 2) := by ring
        _ = (4 : ℝ) ^ n := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
    simpa [Set.indicator, Set.mem_setOf_eq, hle] using hsquare

/-- The squared `L²` distance from `Xₙ` to `1` is exactly `2^n`. -/
private theorem liftedGain_sub_one_secondMoment (n : ℕ) :
    liftedMeasure.{u}[fun ω ↦ (liftedGain n ω - 1) ^ 2] = (2 : ℝ) ^ n := by
  -- Evaluate the squared tail indicator on the tail event.
  calc
    liftedMeasure.{u}[fun ω ↦ (liftedGain n ω - 1) ^ 2] =
        liftedMeasure.real {ω : ULift.{u} ℕ | n ≤ ULift.down ω} * (4 : ℝ) ^ n := by
          rw [liftedGain_sub_one_sq_eq_indicator]
          have hSet : {ω : ULift.{u} ℕ | n ≤ ULift.down ω} = ULift.down ⁻¹' Set.Ici n := by
            ext ω
            simp [Set.mem_Ici]
          rw [hSet]
          rw [integral_indicator_const ((4 : ℝ) ^ n) (measurable_down measurableSet_Ici)
            (μ := liftedMeasure.{u})]
          rw [smul_eq_mul]
    _ = (1 / 2 : ℝ) ^ n * (4 : ℝ) ^ n := by
          rw [liftedMeasureReal_Ici]
    _ = (2 : ℝ) ^ n := by
          rw [← mul_pow]
          norm_num

/-- The `L²` distance from `Xₙ` to `1` is bounded below by `1`. -/
private theorem liftedGain_sub_one_eLpNorm_two_ge_one (n : ℕ) :
    (1 : ℝ≥0∞) ≤ eLpNorm (fun ω ↦ liftedGain n ω - 1) 2 liftedMeasure.{u} := by
  have hInt :
      Integrable (fun ω ↦ (liftedGain n ω - 1) ^ 2) liftedMeasure.{u} := by
    rw [liftedGain_sub_one_sq_eq_indicator]
    exact (integrable_const ((4 : ℝ) ^ n)).indicator (measurable_down measurableSet_Ici)
  have hMem :
      MemLp (fun ω ↦ liftedGain n ω - 1) 2 liftedMeasure.{u} := by
    exact (memLp_two_iff_integrable_sq
      ((martingale_liftedGain.integrable n).aestronglyMeasurable.sub
        aestronglyMeasurable_const)).2 hInt
  have hNorm :
      eLpNorm (fun ω ↦ liftedGain n ω - 1) 2 liftedMeasure.{u} =
        ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ n)) := by
    calc
      eLpNorm (fun ω ↦ liftedGain n ω - 1) 2 liftedMeasure.{u} =
          ENNReal.ofReal
            (ENNReal.toReal
              (eLpNorm (fun ω ↦ liftedGain n ω - 1) 2 liftedMeasure.{u})) := by
            exact (ENNReal.ofReal_toReal hMem.eLpNorm_ne_top).symm
      _ = ENNReal.ofReal
            (lpNorm (fun ω ↦ liftedGain n ω - 1) 2 liftedMeasure.{u}) := by
            rw [toReal_eLpNorm hMem.aestronglyMeasurable]
      _ = ENNReal.ofReal
            (Real.sqrt
              (liftedMeasure.{u}[fun ω ↦ (liftedGain n ω - 1) ^ 2])) := by
            rw [lpNorm_two_eq_sqrt_integral_sq hMem]
      _ = ENNReal.ofReal (Real.sqrt ((2 : ℝ) ^ n)) := by
            rw [liftedGain_sub_one_secondMoment]
  rw [hNorm]
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) by norm_num]
  exact ENNReal.ofReal_le_ofReal <| by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hsqrt : 1 ≤ Real.sqrt ((2 : ℝ) ^ n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hpow
    simpa using hsqrt

/-- In every universe, there is a filtered probability space carrying a real discrete-time
martingale whose time slices belong to `L²` and which converges almost surely to its canonical
limit process but fails to converge to that process in `L²`. -/
theorem _root_.MeasureTheory.exists_martingale_ae_tendsto_not_tendstoInLp_two :
    ∃ (Ω : Type u) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ),
        Martingale X ℱ μ ∧
          (∀ n, MemLp (X n) 2 μ) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
          ¬ TendstoInLp 2 μ X (ℱ.limitProcess X μ) := by
  let μ := liftedMeasure.{u}
  let ℱ := liftedFiltration.{u}
  let X := liftedGain.{u}
  have hX : Martingale X ℱ μ := martingale_liftedGain
  have hX_memLp_two : ∀ n, MemLp (X n) 2 μ := fun n ↦
    (memLp_two_iff_integrable_sq (hX.integrable n).aestronglyMeasurable).2
      (integrable_liftedGain_sq n)
  have h_ae_tendsto_limit :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) := by
    -- The uniform `L¹` bound gives almost-sure convergence to the canonical limit.
    exact hX.submartingale.ae_tendsto_limitProcess (R := 2)
      (fun n ↦ by simpa using liftedGain_eLpNorm_one_le_two.{u} n)
  have h_limit_one : ℱ.limitProcess X μ =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    -- Almost-sure uniqueness identifies the canonical limit with the pathwise limit.
    filter_upwards [Eventually.of_forall liftedGain_tendsto_one, h_ae_tendsto_limit]
      with ω hω_one hω_limit
    exact tendsto_nhds_unique hω_limit hω_one
  have h_not_tendsto :
      ¬ Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) 2 μ) atTop (𝓝 0) := by
    have h_dist_eq (n : ℕ) :
        eLpNorm (X n - ℱ.limitProcess X μ) 2 μ =
          eLpNorm (fun ω ↦ X n ω - 1) 2 μ := by
      -- Replace the canonical limit process by its almost-sure representative `1`.
      refine eLpNorm_congr_ae ?_
      exact EventuallyEq.sub EventuallyEq.rfl h_limit_one
    have h_dist_ge_one :
        ∀ n, (1 : ℝ≥0∞) ≤ eLpNorm (X n - ℱ.limitProcess X μ) 2 μ := by
      intro n
      calc
        (1 : ℝ≥0∞) ≤ eLpNorm (fun ω ↦ X n ω - 1) 2 μ :=
          liftedGain_sub_one_eLpNorm_two_ge_one n
        _ = eLpNorm (X n - ℱ.limitProcess X μ) 2 μ := (h_dist_eq n).symm
    intro h_tendsto
    have h_eventually_lt_one :
        ∀ᶠ n in atTop, eLpNorm (X n - ℱ.limitProcess X μ) 2 μ < 1 := by
      exact h_tendsto (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < 1))
    have h_eventually_ge_one :
        ∀ᶠ n in atTop, (1 : ℝ≥0∞) ≤ eLpNorm (X n - ℱ.limitProcess X μ) 2 μ :=
      Filter.Eventually.of_forall h_dist_ge_one
    have hFalse : ∀ᶠ n : ℕ in atTop, False := by
      filter_upwards [h_eventually_lt_one, h_eventually_ge_one] with n hn_lt hn_ge
      exact (not_lt_of_ge hn_ge) hn_lt
    rcases (show ∃ a : ℕ, ∀ b : ℕ, b < a from by simpa using hFalse) with ⟨a, ha⟩
    exact (Nat.lt_irrefl a) (ha a)
  have h_not_tendstoInLp : ¬ TendstoInLp 2 μ X (ℱ.limitProcess X μ) := by
    intro h_tendsto
    exact h_not_tendsto h_tendsto.tendsto_eLpNorm
  exact ⟨ULift.{u} ℕ, inferInstance, μ, inferInstance, ℱ, X, hX, hX_memLp_two, h_ae_tendsto_limit,
    h_not_tendstoInLp⟩

end ProbabilityTheory.Petersburg.WaitingTime

namespace MeasureTheory

open scoped NNReal

universe u

/-- In every universe, a filtered probability space admits a real discrete-time martingale
that is uniformly bounded in `L¹` and converges almost surely to its canonical limit process
but fails to converge to that process in `L¹`. -/
theorem exists_l1_bounded_martingale_not_tendstoInLp :
    ∃ (Ω : Type u) (m0 : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ),
        Martingale X ℱ μ ∧
          (∃ C : ℝ≥0, ∀ n, eLpNorm (X n) 1 μ ≤ C) ∧
          (∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω))) ∧
          ¬ TendstoInLp 1 μ X (ℱ.limitProcess X μ) := by
  rcases
      ProbabilityTheory.Petersburg.WaitingTime.exists_nonneg_martingale_integral_one_ae_tendsto_zero
    with
    ⟨Ω, m0, μ, hμ, ℱ, X, hX, hX_nonneg, hX_expectation, hX_tendsto_zero⟩
  have h_eLpNorm_eq_one : ∀ n, eLpNorm (X n) 1 μ = 1 := by
    intro n
    calc
      eLpNorm (X n) 1 μ = ENNReal.ofReal (∫ ω, ‖X n ω‖ ∂μ) := by
        rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).aestronglyMeasurable]
        exact (ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n)).symm
      _ = ENNReal.ofReal (μ[X n]) := by
        refine congrArg ENNReal.ofReal ?_
        refine integral_congr_ae ?_
        filter_upwards [Filter.Eventually.of_forall fun ω ↦ hX_nonneg n ω] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg hω]
      _ = 1 := by
        rw [hX_expectation n]
        simp
  have h_l1_bounded : ∃ C : ℝ≥0, ∀ n, eLpNorm (X n) 1 μ ≤ C := by
    refine ⟨1, fun n ↦ ?_⟩
    simpa using le_of_eq (h_eLpNorm_eq_one n)
  have h_finite : IsFiniteMeasure μ :=
    ⟨hμ.measure_univ.symm ▸ ENNReal.one_lt_top⟩
  have h_ae_tendsto_limit :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X n ω) atTop (𝓝 (ℱ.limitProcess X μ ω)) :=
    @Submartingale.ae_tendsto_limitProcess Ω m0 μ ℱ X 1 h_finite hX.submartingale
      fun n ↦ by simpa only [ENNReal.coe_one] using le_of_eq (h_eLpNorm_eq_one n)
  have h_limit_zero :
      ℱ.limitProcess X μ =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hX_tendsto_zero, h_ae_tendsto_limit] with ω hω_zero hω_limit
    exact tendsto_nhds_unique hω_limit hω_zero
  have h_not_tendsto :
      ¬ Tendsto
        (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) 1 μ)
        atTop (𝓝 0) := by
    have h_dist_eq_one :
        ∀ n, eLpNorm (X n - ℱ.limitProcess X μ) 1 μ = 1 := by
      intro n
      calc
        eLpNorm (X n - ℱ.limitProcess X μ) 1 μ = eLpNorm (X n - fun _ ↦ (0 : ℝ)) 1 μ := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [h_limit_zero] with ω hω
          simp [hω]
        _ = eLpNorm (X n) 1 μ := by
          refine eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
          simp
        _ = 1 := h_eLpNorm_eq_one n
    intro h_tendsto
    have h_const :
        Tendsto (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) 1 μ) atTop (𝓝 1) := by
      have h_eq :
          (fun n ↦ eLpNorm (X n - ℱ.limitProcess X μ) 1 μ) = fun _ : ℕ ↦ (1 : ℝ≥0∞) := by
        funext n
        exact h_dist_eq_one n
      simp [h_eq]
    exact one_ne_zero (tendsto_nhds_unique h_const h_tendsto)
  have h_not_tendstoInLp : ¬ TendstoInLp 1 μ X (ℱ.limitProcess X μ) := by
    intro h_tendsto
    exact h_not_tendsto h_tendsto.tendsto_eLpNorm
  exact ⟨Ω, m0, μ, hμ, ℱ, X, hX, h_l1_bounded, h_ae_tendsto_limit, h_not_tendstoInLp⟩

end MeasureTheory
