/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix
public import ReasLib.Probability.Process.Markov.Realization
public import ReasLib.Probability.Process.EntranceTime
import ReasLib.Probability.Process.Markov.OneStep
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.CompleteLattice
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Filter
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith

/-!
# Absorbing a Markov chain at a state

Replacing the row at `a` in a stochastic matrix by the point mass at `a`
makes that state absorbing. The absorbed chain's mass at an endpoint
`w ≠ a` equals the original chain's probability of reaching `w` at that
time while avoiding `a` throughout. Summing over these endpoints gives
the total mass outside `a`, which tends to zero when the original chain
hits `a` almost surely from every starting state.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open Filter MeasureTheory
open scoped Classical ENNReal ProbabilityTheory

noncomputable section

namespace ProbabilityTheory.Absorption

variable {E : Type*}

/-- Replacing row `a` of `q` by the Dirac row at `a` makes `a` absorbing and leaves all other rows unchanged. -/
@[expose] def stepMatrix (a : E) (q : E → E → ℝ≥0∞) : E → E → ℝ≥0∞ :=
  fun z w ↦ if z = a then if w = a then 1 else 0 else q z w

/-- The row at the absorbing state `a` assigns unit mass to `a` and zero mass elsewhere. -/
lemma stepMatrix_apply_at
    (a : E) (q : E → E → ℝ≥0∞) (w : E) :
    stepMatrix a q a w = if w = a then 1 else 0 := by
  -- Proof comment: the absorbing row is built into the definition.
  simp [stepMatrix]

/-- At a state distinct from `a`, the absorbed matrix has the original row of `q`. -/
lemma stepMatrix_apply_of_ne
    (a : E) (q : E → E → ℝ≥0∞) {z w : E} (hz : z ≠ a) :
    stepMatrix a q z w = q z w := by
  -- Proof comment: every row away from `a` is copied verbatim from the original matrix.
  simp [stepMatrix, hz]

/-- Replacing the row at `a` by the Dirac row at `a` preserves stochasticity. -/
lemma stepMatrix_isStochastic
    (a : E) (q : E → E → ℝ≥0∞) (hq : IsStochasticMatrix q) :
    IsStochasticMatrix (stepMatrix a q) := by
  intro z
  by_cases hz : z = a
  · subst z
    -- Proof comment: the absorbing row has exactly one nonzero entry.
    rw [tsum_eq_single a]
    · simp [stepMatrix]
    · intro w hw
      simp [stepMatrix, hw]
  · -- Proof comment: every row away from `a` is unchanged, so stochasticity transfers directly.
    simpa only [stepMatrix, ite_eq_right hz] using hq z

/-- The event that the process has endpoint `w` at time `n` and avoids `a` at every time from zero through `n`. -/
@[expose] def avoidUntilWithEndpoint {Ωq : Type*}
    (a : E) (Xq : ℕ → Ωq → E) (n : ℕ) (w : E) : Set Ωq :=
  -- Proof comment: this records both the prescribed endpoint `Xq n = w` and avoidance of `a`
  -- up to time `n`.
  {ω | Xq n ω = w ∧ ∀ m ≤ n, Xq m ω ≠ a}

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- Bounded avoidance of `a` with a fixed endpoint is measurable in the time-`n` generated history. -/
lemma avoidUntilWithEndpoint_measurableSet
    {Ωq : Type*} [MeasurableSpace Ωq] {Xq : ℕ → Ωq → E}
    (a : E) (_hXq : ∀ n : ℕ, Measurable (Xq n)) (n : ℕ) (w : E) :
    MeasurableSet[generatedFiltrationSpace Xq n] (avoidUntilWithEndpoint a Xq n w) := by
  have hState :
      MeasurableSet[generatedFiltrationSpace Xq n] {ω | Xq n ω = w} := by
    have hXqn : Measurable[generatedFiltrationSpace Xq n] (Xq n) := by
      exact Measurable.of_comap_le <| present_le_generatedFiltrationSpace (X := Xq) n
    rw [show ({ω | Xq n ω = w} : Set Ωq) = Xq n ⁻¹' ({w} : Set E) by
      ext ω
      simp]
    exact hXqn (measurableSet_singleton w)
  have hAvoid :
      MeasurableSet[generatedFiltrationSpace Xq n] {ω | ∀ m ≤ n, Xq m ω ≠ a} := by
    have hrepr :
        {ω | ∀ m ≤ n, Xq m ω ≠ a} =
          ⋂ m : ℕ, if m ≤ n then {ω | Xq m ω ≠ a} else Set.univ := by
      ext ω
      simp
    rw [hrepr]
    refine MeasurableSet.iInter fun m ↦ ?_
    by_cases hm : m ≤ n
    · have hXqm : Measurable[generatedFiltrationSpace Xq n] (Xq m) := by
        exact Measurable.of_comap_le <|
          (present_le_generatedFiltrationSpace Xq m).trans (generatedFiltrationSpace_mono Xq hm)
      have hZero :
          MeasurableSet[generatedFiltrationSpace Xq n] {ω : Ωq | Xq m ω = a} := by
        rw [show ({ω : Ωq | Xq m ω = a} : Set Ωq) =
            Xq m ⁻¹' ({a} : Set E) by
          ext ω
          simp]
        exact hXqm (measurableSet_singleton a)
      have hNonzero :
          MeasurableSet[generatedFiltrationSpace Xq n] {ω : Ωq | Xq m ω ≠ a} := by
        rw [show ({ω : Ωq | Xq m ω ≠ a} : Set Ωq) =
            ({ω : Ωq | Xq m ω = a} : Set Ωq)ᶜ by
          ext ω
          simp]
        exact hZero.compl
      simpa [hm] using hNonzero
    · simp [hm]
  have hrepr :
      avoidUntilWithEndpoint a Xq n w =
        {ω | Xq n ω = w} ∩ {ω | ∀ m ≤ n, Xq m ω ≠ a} := by
    ext ω
    simp [avoidUntilWithEndpoint]
  -- Proof comment: both the endpoint condition and the bounded avoidance condition are already
  -- determined by the time-`n` history.
  rw [hrepr]
  exact hState.inter hAvoid

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
/-- Bounded avoidance of `a` with endpoint `a` is impossible. -/
lemma avoidUntilWithEndpoint_eq_empty_at
    {Ωq : Type*} {Xq : ℕ → Ωq → E}
    (a : E) (n : ℕ) :
    avoidUntilWithEndpoint a Xq n a = (∅ : Set Ωq) := by
  ext ω
  constructor
  · intro hω
    exact False.elim <| (hω.2 n le_rfl) hω.1
  · simp [avoidUntilWithEndpoint]

section

variable [Countable E]

/-- Under a free realization starting at `z`, avoidance of `a` through time `n` with endpoint `w ≠ a` has the same probability as the absorbed kernel assigns to `{w}` at time `n`. -/
theorem avoidEndpointProb_eq_stepMass
    {Ωq : Type*} [MeasurableSpace Ωq]
    {q : E → E → ℝ≥0∞}
    {Pq : E → ProbabilityMeasure Ωq}
    {Xq : ℕ → Ωq → E}
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Xq]
    (a : E) [IsMarkovKernel (discreteMatrixKernel (stepMatrix a q))] :
    ∀ n : ℕ, ∀ z : E, ∀ {w : E}, w ≠ a →
      (Pq z : Measure Ωq) (avoidUntilWithEndpoint a Xq n w) =
        ((discreteMatrixKernel (stepMatrix a q) ^ n) z)
          ({w} : Set E) := by
  let κAbs : Kernel E E := discreteMatrixKernel (stepMatrix a q)
  let hqreal :
      IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Xq := inferInstance
  intro n
  induction n with
  | zero =>
      intro z w hw
      have hset : avoidUntilWithEndpoint a Xq 0 w = {ω | Xq 0 ω = w} := by
        -- Proof comment: at time `0`, the endpoint condition already forces avoidance of `a`.
        ext ω
        constructor
        · intro hω
          exact hω.1
        · intro hω
          refine ⟨hω, ?_⟩
          intro m hm
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0
          intro hzero
          exact hw (hω.symm.trans hzero)
      rw [hset]
      rw [show ({ω | Xq 0 ω = w} : Set Ωq) = Xq 0 ⁻¹' ({w} : Set E) by
        ext ω
        simp]
      rw [← Measure.map_apply (hqreal.measurable_process 0) (measurableSet_singleton w)]
      rw [hqreal.transition_eq z 0]
      simp
  | succ n ih =>
      intro z w hw
      let μ : Measure Ωq := (Pq z : Measure Ωq)
      have hUnion :
          avoidUntilWithEndpoint a Xq (n + 1) w =
            ⋃ c : E,
              avoidUntilWithEndpoint a Xq n c ∩ {ω | Xq (n + 1) ω = w} := by
            ext ω
            constructor
            · intro hω
              refine Set.mem_iUnion.2 ⟨Xq n ω, ?_⟩
              refine ⟨?_, hω.1⟩
              refine ⟨rfl, ?_⟩
              intro m hm
              exact hω.2 m (Nat.le_trans hm (Nat.le_succ _))
            · intro hω
              rcases Set.mem_iUnion.1 hω with ⟨c, hcω⟩
              refine ⟨hcω.2, ?_⟩
              intro m hm
              rcases Nat.eq_or_lt_of_le hm with rfl | hm_lt
              · intro hzero
                exact hw (hcω.2.symm.trans hzero)
              · exact hcω.1.2 m (Nat.le_of_lt_succ hm_lt)
      have hPairwise :
          Pairwise fun c d : E ↦
            Disjoint
              (avoidUntilWithEndpoint a Xq n c ∩ {ω | Xq (n + 1) ω = w})
              (avoidUntilWithEndpoint a Xq n d ∩ {ω | Xq (n + 1) ω = w}) := by
            intro c d hcd
            refine Set.disjoint_left.2 ?_
            intro ω hc hd
            apply hcd
            exact hc.1.1.symm.trans hd.1.1
      have hMeas :
          ∀ c : E,
            MeasurableSet
              (avoidUntilWithEndpoint a Xq n c ∩ {ω | Xq (n + 1) ω = w}) := by
            intro c
            have hAvoid_hist :
                MeasurableSet[generatedFiltrationSpace Xq n]
                  (avoidUntilWithEndpoint a Xq n c) :=
              avoidUntilWithEndpoint_measurableSet a hqreal.measurable_process n c
            have hAvoid :
                MeasurableSet (avoidUntilWithEndpoint a Xq n c) := by
              exact (generatedFiltrationSpace_le_ambient Xq hqreal.measurable_process n) _
                hAvoid_hist
            have hState :
                MeasurableSet ({ω | Xq (n + 1) ω = w} : Set Ωq) := by
              rw [show ({ω | Xq (n + 1) ω = w} : Set Ωq) =
                  Xq (n + 1) ⁻¹' ({w} : Set E) by
                ext ω
                simp]
              exact (hqreal.measurable_process (n + 1)) (measurableSet_singleton w)
            exact hAvoid.inter hState
      -- Proof comment: decompose by the time-`n` endpoint, factor each history slice through the
      -- free one-step row, and replace that row by the absorbed row away from `a`.
      calc
        μ (avoidUntilWithEndpoint a Xq (n + 1) w) =
            ∑' c : E,
              μ (avoidUntilWithEndpoint a Xq n c ∩ {ω | Xq (n + 1) ω = w}) := by
                rw [hUnion]
                exact MeasureTheory.measure_iUnion hPairwise hMeas
        _ =
            ∑' c : E,
              (discreteMatrixKernel (stepMatrix a q) c
                  ({w} : Set E)) *
                ((κAbs ^ n) z) ({c} : Set E) := by
                  refine tsum_congr fun c ↦ ?_
                  by_cases hc : c ≠ a
                  · have hAvoid_meas :
                        MeasurableSet[generatedFiltrationSpace Xq n]
                          (avoidUntilWithEndpoint a Xq n c) :=
                      avoidUntilWithEndpoint_measurableSet a hqreal.measurable_process n c
                    have hAvoid_meas_ambient :
                        MeasurableSet (avoidUntilWithEndpoint a Xq n c) := by
                      exact
                        (generatedFiltrationSpace_le_ambient Xq hqreal.measurable_process n) _
                          hAvoid_meas
                    have hAvoid_measFiltration :
                        MeasurableSet[generatedFiltrationSpace Xq n]
                          (avoidUntilWithEndpoint a Xq n c) := hAvoid_meas
                    have hAvoid_state :
                        ∀ ⦃ω : Ωq⦄, ω ∈ avoidUntilWithEndpoint a Xq n c → Xq n ω = c := by
                      intro ω hω
                      exact hω.1
                    change μ (avoidUntilWithEndpoint a Xq n c ∩ Xq (n + 1) ⁻¹' {w}) = _
                    dsimp [μ]
                    rw [IsMarkovProcessRealization.measure_inter_eq_mul_of_state
                      (κ := discreteMatrixKernel q) (P := Pq) (X := Xq) z c n 1
                      (avoidUntilWithEndpoint a Xq n c) (measurableSet_singleton w)
                      hAvoid_meas_ambient hAvoid_measFiltration hAvoid_state, pow_one]
                    have hrow : discreteMatrixKernel q c {w} =
                        discreteMatrixKernel (stepMatrix a q) c {w} :=
                      (discreteMatrixKernel_apply_singleton q w c).trans
                        (((discreteMatrixKernel_apply_singleton (stepMatrix a q) w c).trans
                          (stepMatrix_apply_of_ne a q hc)).symm)
                    exact congrArg₂ (· * ·) hrow (ih z hc)
                  · have hczero : c = a := not_ne_iff.mp hc
                    subst c
                    have hrow_zero :
                        discreteMatrixKernel (stepMatrix a q) a
                          ({w} : Set E) = 0 := by
                      rw [discreteMatrixKernel_apply_singleton,
                        stepMatrix_apply_at]
                      simp [hw]
                    rw [avoidUntilWithEndpoint_eq_empty_at (Xq := Xq) a n]
                    rw [hrow_zero]
                    simp
        _ = ((κAbs ^ (n + 1)) z) ({w} : Set E) := by
              rw [Kernel.pow_succ_apply_eq_lintegral κAbs n z (measurableSet_singleton w)]
              rw [MeasureTheory.lintegral_countable']

/-- The mass of states other than `a` under the absorbed law at time `n` equals the free probability of avoiding `a` through time `n`. -/
theorem offStateMass_eq_avoidProb
    {Ωq : Type*} [MeasurableSpace Ωq]
    {q : E → E → ℝ≥0∞}
    {Pq : E → ProbabilityMeasure Ωq}
    {Xq : ℕ → Ωq → E}
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Xq]
    (a : E) [IsMarkovKernel (discreteMatrixKernel (stepMatrix a q))]
    (z : E) (n : ℕ) :
    ((discreteMatrixKernel (stepMatrix a q) ^ n) z)
        {w : E | w ≠ a} =
      (Pq z : Measure Ωq) {ω | ∀ m ≤ n, Xq m ω ≠ a} := by
  let κAbs : Kernel E E := discreteMatrixKernel (stepMatrix a q)
  let offDiag : Set E := {w : E | w ≠ a}
  let μ : Measure Ωq := (Pq z : Measure Ωq)
  let hqreal :
      IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Xq := inferInstance
  have hMass :
      ((κAbs ^ n) z) offDiag =
        ∑' w : {u : E // u ∈ offDiag},
          ((κAbs ^ n) z) ({(w : E)} : Set E) := by
    calc
      ((κAbs ^ n) z) offDiag =
          ∑' w : E,
            offDiag.indicator
              (fun w ↦ ((κAbs ^ n) z) ({w} : Set E)) w := by
                simpa using
                  (Measure.tsum_indicator_apply_singleton ((κAbs ^ n) z) offDiag
                    (show MeasurableSet offDiag from MeasurableSet.of_discrete)).symm
      _ =
          ∑' w : {u : E // u ∈ offDiag},
            ((κAbs ^ n) z) ({(w : E)} : Set E) := by
              rw [← tsum_subtype offDiag
                (fun w : E ↦ ((κAbs ^ n) z) ({w} : Set E))]
  have hUnion :
      {ω | ∀ m ≤ n, Xq m ω ≠ a} =
        ⋃ w : {u : E // u ∈ offDiag}, avoidUntilWithEndpoint a Xq n w := by
      ext ω
      constructor
      · intro hω
        refine Set.mem_iUnion.2 ⟨⟨Xq n ω, hω n le_rfl⟩, ?_⟩
        exact ⟨rfl, hω⟩
      · intro hω
        rcases Set.mem_iUnion.1 hω with ⟨w, hw⟩
        exact hw.2
  have hAvoid :
      μ {ω | ∀ m ≤ n, Xq m ω ≠ a} =
        ∑' w : {u : E // u ∈ offDiag},
          μ (avoidUntilWithEndpoint a Xq n w) := by
    have hPairwise :
        Pairwise fun w₁ w₂ : {u : E // u ∈ offDiag} ↦
          Disjoint
            (avoidUntilWithEndpoint a Xq n (w₁ : E))
            (avoidUntilWithEndpoint a Xq n (w₂ : E)) := by
          intro w₁ w₂ hw
          refine Set.disjoint_left.2 ?_
          intro ω h₁ h₂
          apply hw
          exact Subtype.ext <| h₁.1.symm.trans h₂.1
    have hMeas :
        ∀ w : {u : E // u ∈ offDiag},
          MeasurableSet (avoidUntilWithEndpoint a Xq n (w : E)) := by
          intro w
          have hAvoid_hist :
              MeasurableSet[generatedFiltrationSpace Xq n]
                (avoidUntilWithEndpoint a Xq n (w : E)) :=
            avoidUntilWithEndpoint_measurableSet a hqreal.measurable_process n (w : E)
          exact
            (generatedFiltrationSpace_le_ambient Xq hqreal.measurable_process n) _ hAvoid_hist
    rw [hUnion]
    exact MeasureTheory.measure_iUnion hPairwise hMeas
  -- Proof comment: decompose the absorbed mass outside `a` into singleton endpoints and match each
  -- singleton mass with the corresponding bounded free avoidance endpoint event.
  calc
    ((κAbs ^ n) z) offDiag =
        ∑' w : {u : E // u ∈ offDiag},
          ((κAbs ^ n) z) ({(w : E)} : Set E) := hMass
    _ =
        ∑' w : {u : E // u ∈ offDiag},
          μ (avoidUntilWithEndpoint a Xq n w) := by
            refine tsum_congr fun w ↦ ?_
            symm
            simpa [μ, offDiag] using
              avoidEndpointProb_eq_stepMass
                (Pq := Pq) (Xq := Xq) a n z (w := (w : E)) w.2
    _ = μ {ω | ∀ m ≤ n, Xq m ω ≠ a} := hAvoid.symm

end

/-- If the free process hits `a` at a positive time almost surely from every start, the probability of avoiding `a` through time `n` tends to zero. -/
theorem avoidProb_tendsto_zero_of_hit_prob_eq_one
    {Ωq : Type*} [MeasurableSpace Ωq]
    {q : E → E → ℝ≥0∞}
    {Pq : E → ProbabilityMeasure Ωq}
    {Xq : ℕ → Ωq → E}
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Xq]
    (a : E) (hHit : ∀ z : E, everHitsProbability Pq Xq z a = 1) (z : E) :
    Tendsto
      (fun n ↦ (Pq z : Measure Ωq) {ω | ∀ m ≤ n, Xq m ω ≠ a})
      atTop (nhds 0) := by
  let μ : Measure Ωq := (Pq z : Measure Ωq)
  let avoidUpTo : ℕ → Set Ωq := fun n ↦ {ω | ∀ m ≤ n, Xq m ω ≠ a}
  let noHit : Set Ωq := {ω | ∀ m : ℕ, Xq m ω ≠ a}
  let noPositiveHit : Set Ωq := {ω | ∀ m : ℕ, 0 < m → Xq m ω ≠ a}
  let hitZero : Set Ωq := {ω | ∃ m : ℕ, 0 < m ∧ Xq m ω = a}
  let hReal :
      IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Xq := inferInstance
  have hAvoid_meas : ∀ n : ℕ, MeasurableSet (avoidUpTo n) := by
    intro n
    have hrepr :
        avoidUpTo n = ⋂ m : ℕ, if m ≤ n then {ω | Xq m ω ≠ a} else Set.univ := by
      ext ω
      simp [avoidUpTo]
    rw [hrepr]
    refine MeasurableSet.iInter fun m ↦ ?_
    by_cases hm : m ≤ n
    · have hZero : MeasurableSet ({ω : Ωq | Xq m ω = a} : Set Ωq) := by
        rw [show ({ω : Ωq | Xq m ω = a} : Set Ωq) =
            Xq m ⁻¹' ({a} : Set E) by
          ext ω
          simp]
        exact (hReal.measurable_process m) (measurableSet_singleton a)
      have hNonzero : MeasurableSet ({ω : Ωq | Xq m ω ≠ a} : Set Ωq) := by
        rw [show ({ω : Ωq | Xq m ω ≠ a} : Set Ωq) =
            ({ω : Ωq | Xq m ω = a} : Set Ωq)ᶜ by
          ext ω
          simp]
        exact hZero.compl
      simpa [hm] using hNonzero
    · simp [hm]
  have hNoPositiveHit_meas : MeasurableSet noPositiveHit := by
    have hrepr :
        noPositiveHit = ⋂ m : ℕ, if 0 < m then {ω | Xq m ω ≠ a} else Set.univ := by
      ext ω
      simp [noPositiveHit]
    rw [hrepr]
    refine MeasurableSet.iInter fun m ↦ ?_
    by_cases hm : 0 < m
    · have hZero : MeasurableSet ({ω : Ωq | Xq m ω = a} : Set Ωq) := by
        rw [show ({ω : Ωq | Xq m ω = a} : Set Ωq) =
            Xq m ⁻¹' ({a} : Set E) by
          ext ω
          simp]
        exact (hReal.measurable_process m) (measurableSet_singleton a)
      have hNonzero : MeasurableSet ({ω : Ωq | Xq m ω ≠ a} : Set Ωq) := by
        rw [show ({ω : Ωq | Xq m ω ≠ a} : Set Ωq) =
            ({ω : Ωq | Xq m ω = a} : Set Ωq)ᶜ by
          ext ω
          simp]
        exact hZero.compl
      simpa [hm] using hNonzero
    · simp [hm]
  have hAntitone : Antitone avoidUpTo := by
    intro n m hnm ω hω k hk
    exact hω k (le_trans hk hnm)
  have hInter : (⋂ n : ℕ, avoidUpTo n) = noHit := by
    ext ω
    constructor
    · intro hω m
      exact (Set.mem_iInter.1 hω) m m le_rfl
    · intro hω
      refine Set.mem_iInter.2 ?_
      intro n
      exact fun m _ ↦ hω m
  have hHit_compl : hitZero = noPositiveHitᶜ := by
    ext ω
    simp [hitZero, noPositiveHit]
  have hNoHit_subset : noHit ⊆ noPositiveHit := by
    intro ω hω m hm
    exact hω m
  have hAvoid_tendsto :
      Tendsto (fun n ↦ μ (avoidUpTo n)) atTop (nhds (μ (⋂ n : ℕ, avoidUpTo n))) := by
    exact
      tendsto_measure_iInter_atTop
        (μ := μ)
        (s := avoidUpTo)
        (fun n ↦ (hAvoid_meas n).nullMeasurableSet)
        hAntitone
        ⟨0, by finiteness⟩
  have hHit_real : μ.real hitZero = 1 := by
    simpa [μ, hitZero, everHitsProbability_def] using hHit z
  have hNoPositiveHit_real : μ.real noPositiveHit = 0 := by
    have hsum :
        μ.real noPositiveHit + μ.real hitZero = μ.real Set.univ := by
      rw [hHit_compl]
      simpa using measureReal_add_measureReal_compl (μ := μ) hNoPositiveHit_meas
    have huniv : μ.real Set.univ = 1 := by
      simp [μ]
    linarith
  have hNoPositiveHit_zero : μ noPositiveHit = 0 := by
    exact (measureReal_eq_zero_iff (μ := μ) (s := noPositiveHit)).1 hNoPositiveHit_real
  have hInter_zero : μ (⋂ n : ℕ, avoidUpTo n) = 0 := by
    rw [hInter]
    exact le_antisymm
      (le_trans (measure_mono hNoHit_subset) hNoPositiveHit_zero.le)
      bot_le
  -- Proof comment: continuity from above reduces the bounded avoidance events to the infinite
  -- no-hit event, and the almost-sure hit hypothesis makes that limit event null.
  simpa [μ, hInter_zero] using hAvoid_tendsto

variable [Countable E]

/-- The time-`n` mass outside `a` for the absorbed kernel tends to zero if the free process hits `a` at a positive time almost surely from every start. -/
theorem offStateMass_tendsto_zero_of_hit_prob_eq_one
    {Ωq : Type*} [MeasurableSpace Ωq]
    {q : E → E → ℝ≥0∞}
    {Pq : E → ProbabilityMeasure Ωq}
    {Xq : ℕ → Ωq → E}
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel q ^ n) Pq Xq]
    (a : E) [IsMarkovKernel (discreteMatrixKernel (stepMatrix a q))]
    (hHit : ∀ z : E, everHitsProbability Pq Xq z a = 1) (z : E) :
    Tendsto
      (fun n ↦
        ((discreteMatrixKernel (stepMatrix a q) ^ n) z)
          {w : E | w ≠ a})
      atTop (nhds 0) := by
  have hAvoid :
      Tendsto
        (fun n ↦ (Pq z : Measure Ωq) {ω | ∀ m ≤ n, Xq m ω ≠ a})
        atTop (nhds 0) :=
    avoidProb_tendsto_zero_of_hit_prob_eq_one
      (q := q) (Pq := Pq) (Xq := Xq) a hHit z
  have hfun :
      (fun n ↦
        ((discreteMatrixKernel (stepMatrix a q) ^ n) z)
          {w : E | w ≠ a}) =
        (fun n ↦ (Pq z : Measure Ωq) {ω | ∀ m ≤ n, Xq m ω ≠ a}) := by
    funext n
    exact
      offStateMass_eq_avoidProb
        (q := q) (Pq := Pq) (Xq := Xq) a z n
  -- Proof comment: compare the absorbed mass outside `a` with the bounded avoidance probability.
  simpa [hfun] using hAvoid

end ProbabilityTheory.Absorption
