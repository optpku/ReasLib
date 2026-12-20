/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.Range

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Recurrence for centered stationary integer increments

The partial sums of a stationary integer-valued process return to zero infinitely
often almost surely if the zeroth increment is integrable and its conditional
expectation given the shift-invariant `σ`-algebra on path space vanishes. The
ergodic theorem gives sublinear growth of the sums, so the normalized range tends
to zero. The stationary range limit then forces the no-return event to have
probability zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

public section

open Filter MeasureTheory
open scoped BigOperators MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory.RandomWalk

/-- The Birkhoff average of the real zeroth coordinate under the one-sided shift is the real
partial sum divided by time. -/
private lemma birkhoffAverage_evalZero_eq_partialSumDiv (ω : ℕ → ℤ) (n : ℕ) :
    birkhoffAverage ℝ (fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)
      (fun ξ : ℕ → ℤ ↦ (ξ 0 : ℝ)) n ω =
      ((pathPartialSum ω n : ℤ) : ℝ) / n := by
  -- Expand the Birkhoff sum, rewrite each shifted zeroth coordinate as the
  -- corresponding path increment, and identify the resulting finite sum with the partial sum.
  rw [birkhoffAverage, birkhoffSum, smul_eq_mul, div_eq_mul_inv]
  have hsum :
      ∑ k ∈ Finset.range n, ((((fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)^[k]) ω 0 : ℤ) : ℝ) =
        ((pathPartialSum ω n : ℤ) : ℝ) := by
    calc
      ∑ k ∈ Finset.range n, ((((fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)^[k]) ω 0 : ℤ) : ℝ) =
          ∑ k ∈ Finset.range n, (ω k : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hcoord : ((fun (ξ : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ξ j)^[k]) ω 0 =
            ω (k + 0) := Stream'.iterate_tail_apply ω k 0
        rw [hcoord, Nat.add_zero]
      _ = ((pathPartialSum ω n : ℤ) : ℝ) := by
        simp [pathPartialSum]
  rw [hsum]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

section

variable [IsProbabilityMeasure P]

/-- For a measurable path map with integrable real zeroth coordinate, conditional centeredness
given the pullback of the shift-invariant σ-algebra implies conditional centeredness under
the path law given the shift-invariant σ-algebra. -/
private lemma pathLawEvalZeroCondExp_ae_eq_zero_of_measurablePathMap
    (hX0_integrable : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hcentered :
      P[(fun ω ↦ (X 0 ω : ℝ)) |
          MeasurableSpace.comap
            (fun ω ↦ fun n ↦ X n ω)
            (MeasurableSpace.invariants (fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j))] =ᵐ[P] 0)
    (hψ_meas : Measurable (fun ω ↦ fun n ↦ X n ω)) :
    let ψ : Ω → (ℕ → ℤ) := fun ω n ↦ X n ω
    let Q : Measure (ℕ → ℤ) := Measure.map ψ P
    Q[(fun ξ ↦ (ξ 0 : ℝ)) |
        MeasurableSpace.invariants (fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)] =ᵐ[Q] 0 := by
  let shift : (ℕ → ℤ) → ℕ → ℤ := fun ω j ↦ Stream'.tail ω j
  let ψ : Ω → (ℕ → ℤ) := fun ω n ↦ X n ω
  let Q : Measure (ℕ → ℤ) := Measure.map ψ P
  have hψ_aemeas : AEMeasurable ψ P := hψ_meas.aemeasurable
  have hℐle : (MeasurableSpace.invariants shift) ≤ (inferInstance : MeasurableSpace (ℕ → ℤ)) :=
    MeasurableSpace.invariants_le shift
  have hψℐ_meas : Measurable[‹MeasurableSpace Ω›, (MeasurableSpace.invariants shift)] ψ := hψ_meas.mono le_rfl hℐle
  have hmComap : MeasurableSpace.comap ψ (MeasurableSpace.invariants shift) ≤ ‹MeasurableSpace Ω› := hψℐ_meas.comap_le
  have hEval0_meas :
      AEStronglyMeasurable (fun ξ : ℕ → ℤ ↦ (ξ 0 : ℝ)) Q := by
    exact
      (((measurable_of_countable ((↑) : ℤ → ℝ)).comp
          (measurable_pi_apply 0)).aestronglyMeasurable)
  have hEval0_int : Integrable (fun ξ : ℕ → ℤ ↦ (ξ 0 : ℝ)) Q := by
    refine (integrable_map_measure hEval0_meas hψ_aemeas).2 ?_
    exact hX0_integrable
  have hPathCond_meas :
      AEStronglyMeasurable (fun ξ : ℕ → ℤ ↦ Q[(fun η ↦ (η 0 : ℝ)) | MeasurableSpace.invariants shift] ξ) Q := by
    let hCondStrong : StronglyMeasurable[(MeasurableSpace.invariants shift)] (Q[(fun η ↦ (η 0 : ℝ)) | MeasurableSpace.invariants shift]) :=
      stronglyMeasurable_condExp
    exact (hCondStrong.mono hℐle).aestronglyMeasurable
  have hPullbackCond_int :
      Integrable (fun ω ↦ Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] (ψ ω)) P := by
    exact (integrable_map_measure hPathCond_meas hψ_aemeas).1 integrable_condExp
  have hPullbackCond_meas :
      AEStronglyMeasurable[MeasurableSpace.comap ψ (MeasurableSpace.invariants shift)]
        (fun ω ↦ Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] (ψ ω)) P := by
    let hCondStrong : StronglyMeasurable[(MeasurableSpace.invariants shift)] (Q[(fun η ↦ (η 0 : ℝ)) | MeasurableSpace.invariants shift]) :=
      stronglyMeasurable_condExp
    exact
      (hCondStrong.comp_measurable (comap_measurable ψ)).aestronglyMeasurable
  have hPullbackCondEq :
      (fun ω ↦ Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] (ψ ω)) =ᵐ[P]
        P[(fun ω ↦ (X 0 ω : ℝ)) | MeasurableSpace.comap ψ (MeasurableSpace.invariants shift)] := by
    -- On each pulled-back invariant test set, move the path-space conditional
    -- expectation integral to `Q`, use the path-space owner theorem there, and push the zeroth
    -- coordinate integral back to `Ω`.
    refine ae_eq_condExp_of_forall_setIntegral_eq hmComap hX0_integrable
      (fun _ _ _ ↦ hPullbackCond_int.integrableOn) ?_ hPullbackCond_meas
    intro s hs _
    obtain ⟨t, ht, rfl⟩ := hs
    have ht_ambient : MeasurableSet t := hℐle t ht
    calc
      ∫ ω in ψ ⁻¹' t, Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] (ψ ω) ∂P =
          ∫ ξ in t, Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] ξ ∂Q := by
        simpa [Q, ψ] using
          (setIntegral_map ht_ambient hPathCond_meas hψ_aemeas).symm
      _ = ∫ ξ in t, (ξ 0 : ℝ) ∂Q := by
        exact setIntegral_condExp hℐle hEval0_int ht
      _ = ∫ ω in ψ ⁻¹' t, (X 0 ω : ℝ) ∂P := by
        simpa [Q, ψ] using
          (setIntegral_map ht_ambient hEval0_meas hψ_aemeas)
  have hPullbackZero :
      ∀ᵐ ω ∂P, Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] (ψ ω) = 0 := by
    -- Once the pulled-back path-space conditional expectation is identified with
    -- the source conditional expectation, the centeredness hypothesis closes it immediately.
    exact hPullbackCondEq.trans hcentered
  have hZeroSet :
      MeasurableSet {ξ : ℕ → ℤ | Q[(fun η ↦ (η 0 : ℝ)) | MeasurableSpace.invariants shift] ξ = 0} := by
    let hCondStrong : StronglyMeasurable[(MeasurableSpace.invariants shift)] (Q[(fun η ↦ (η 0 : ℝ)) | MeasurableSpace.invariants shift]) :=
      stronglyMeasurable_condExp
    simpa using
      (hCondStrong.mono hℐle).measurableSet_eq_fun stronglyMeasurable_zero
  have hZeroAeQ :
      ∀ᵐ ξ ∂Q, Q[(fun η ↦ (η 0 : ℝ)) | MeasurableSpace.invariants shift] ξ = 0 := by
    have hZeroAeP :
        ∀ᵐ ω ∂P, ψ ω ∈ {ξ : ℕ → ℤ | Q[(fun η ↦ (η 0 : ℝ)) | MeasurableSpace.invariants shift] ξ = 0} := by
      simpa [Set.mem_ofPred_eq] using hPullbackZero
    exact (ae_map_iff hψ_aemeas hZeroSet).2 hZeroAeP
  exact hZeroAeQ

/-- If the path map is measurable and the real zeroth coordinate is integrable and conditionally
centered given the pulled-back shift-invariant σ-algebra, then the coordinate under the path
law is conditionally centered given the shift-invariant σ-algebra. -/
private lemma pathLawEvalZeroCondExp_ae_eq_zero
    (hψ_meas : Measurable (fun ω ↦ fun n ↦ X n ω))
    (hX0_integrable : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hcentered :
      P[(fun ω ↦ (X 0 ω : ℝ)) |
          MeasurableSpace.comap
            (fun ω ↦ fun n ↦ X n ω)
            (MeasurableSpace.invariants (fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j))] =ᵐ[P] 0) :
    let ψ : Ω → (ℕ → ℤ) := fun ω n ↦ X n ω
    let Q : Measure (ℕ → ℤ) := Measure.map ψ P
    Q[(fun ξ ↦ (ξ 0 : ℝ)) |
        MeasurableSpace.invariants (fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)] =ᵐ[Q] 0 := by
  exact pathLawEvalZeroCondExp_ae_eq_zero_of_measurablePathMap
    hX0_integrable hcentered hψ_meas

end

/-- If an almost-everywhere measurable shifted path map has law `Q` and the no-return event
is `Q`-null, then its shifted paths almost surely lie outside that event. -/
private lemma ae_shiftedPath_not_neverReturnsToOrigin
    {ψ : Ω → ℕ → ℤ} {Q : Measure (ℕ → ℤ)} (n : ℕ)
    (hNoReturnNull : Q neverReturnsToOrigin = 0)
    (hshiftLaw : Measure.map (((fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)^[n]) ∘ ψ) P = Q)
    (hshiftAemeas : AEMeasurable ((((fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)^[n]) ∘ ψ)) P) :
    ∀ᵐ ω ∂P, (((fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)^[n]) (ψ ω)) ∉ neverReturnsToOrigin := by
  -- Transport the complement event from the shifted path law back to `Ω` via
  -- `ae_map_iff`, avoiding any per-`n` measure computation on preimages.
  have hNotMemAeQ : ∀ᵐ ξ ∂Q, ξ ∉ neverReturnsToOrigin := by
    exact compl_mem_ae_iff.2 hNoReturnNull
  have hNotMemAeMap :
      ∀ᵐ ξ ∂Measure.map ((((fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)^[n]) ∘ ψ)) P,
        ξ ∉ neverReturnsToOrigin := by
    simpa [hshiftLaw] using hNotMemAeQ
  exact
    (ae_map_iff hshiftAemeas measurableSet_neverReturnsToOrigin.compl).1 <| by
      simpa [Function.comp_apply] using hNotMemAeMap

/-- If each shifted path almost surely avoids the no-return event, then almost every path
revisits its current partial sum at a strictly later time after every time. -/
private lemma ae_revisitCurrentPartialSum_everyShift
    {ψ : Ω → ℕ → ℤ}
    (hshifted :
      ∀ n : ℕ,
        ∀ᵐ ω ∂P, (((fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j)^[n]) (ψ ω)) ∉ neverReturnsToOrigin) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ j : ℕ, 0 < j ∧
      pathPartialSum (ψ ω) (n + j) = pathPartialSum (ψ ω) n := by
  -- Bundle the per-shift full-measure statements with `ae_all_iff`, then rewrite
  -- the no-return event as the absence of a later revisit to the current partial sum.
  refine ae_all_iff.2 fun n ↦ ?_
  filter_upwards [hshifted n] with ω hω
  have hnotNever :=
    (mem_neverReturnsToOrigin_iterate_tail_iff (ψ ω) n).not.mp hω
  push Not at hnotNever
  simpa using hnotNever

section

variable [IsProbabilityMeasure P]

/-- If almost every path revisits its current partial sum at a later time after every time,
then there is a measurable set of probability one on which this holds pointwise. -/
private lemma exists_fullMeasure_subset_revisit
    {ψ : Ω → ℕ → ℤ}
    (hRevisitAe :
      ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ j : ℕ, 0 < j ∧
        pathPartialSum (ψ ω) (n + j) = pathPartialSum (ψ ω) n) :
    ∃ B : Set Ω, MeasurableSet B ∧ P B = 1 ∧
      B ⊆
        {ω | ∀ n : ℕ, ∃ j : ℕ, 0 < j ∧
          pathPartialSum (ψ ω) (n + j) = pathPartialSum (ψ ω) n} := by
  let C : Set Ω := {ω | ∀ n : ℕ, ∃ j : ℕ, 0 < j ∧
    pathPartialSum (ψ ω) (n + j) = pathPartialSum (ψ ω) n}
  have hCae : C ∈ ae P := by
    -- The raw universal revisit set is exactly the almost-sure property encoded
    -- by `hRevisitAe`.
    exact hRevisitAe
  have hCcomplZero : P Cᶜ = 0 := by
    have hCcomplComplAe : Cᶜᶜ ∈ ae P := by
      simpa using hCae
    exact compl_mem_ae_iff.1 hCcomplComplAe
  obtain ⟨N, hCcomplSubset, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hCcomplZero
  refine ⟨Nᶜ, hNmeas.compl, ?_, ?_⟩
  · -- The complement of a measurable null set has probability one.
    exact (mem_ae_iff_prob_eq_one hNmeas.compl).1 (compl_mem_ae_iff.2 hNzero)
  · -- Outside the measurable exceptional superset `N`, one cannot lie in `Cᶜ`.
    intro ω hω
    have hωnotN : ω ∉ N := by
      simpa using hω
    by_contra hωC
    have hωN : ω ∈ N := hCcomplSubset hωC
    exact hωnotN hωN

end

omit [MeasurableSpace Ω] in
/-- A sample path that revisits each current partial sum at a strictly later time belongs
to the infinite-return event. -/
private lemma mem_returnsToZeroInfinitelyOften_of_revisit
    (ω : Ω)
    (hrevisit :
      ∀ n : ℕ, ∃ j : ℕ, 0 < j ∧
        pathPartialSum (fun k ↦ X k ω) (n + j) =
          pathPartialSum (fun k ↦ X k ω) n) :
    ω ∈ returnsToZeroInfinitelyOften X := by
  -- This is the deterministic return-time recursion already encoded in
  -- `frequently_pathPartialSum_zero_of_revisit`.
  simpa [returnsToZeroInfinitelyOften] using
    (frequently_pathPartialSum_zero_of_revisit (fun k ↦ X k ω) hrevisit)

variable [IsProbabilityMeasure P]

/-- For a stationary integer-valued process with a measurable path map and integrable real
zeroth coordinate, suppose the conditional expectation of that coordinate is zero almost
surely given the pullback of the one-sided shift-invariant σ-algebra. Then the partial sums
return to zero infinitely often with probability one. Stationarity gives integrability of
the remaining coordinates by identical distribution. The partial sum at time `n + 1`
uses increments at indices `0` through `n`. -/
theorem measure_returnsToZeroInfinitelyOften_eq_one
    (hstationary : IsStationaryProcess X P)
    (hpath_meas : Measurable (fun ω ↦ fun n ↦ X n ω))
    (hX0_integrable : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hcentered :
      P[(fun ω ↦ (X 0 ω : ℝ)) |
        MeasurableSpace.comap (fun ω n ↦ X n ω)
          (MeasurableSpace.invariants (fun (ω : ℕ → ℤ) (j : ℕ) ↦ Stream'.tail ω j))] =ᵐ[P] 0) :
    P (returnsToZeroInfinitelyOften X) = 1 := by
  classical
  let ψ : Ω → (ℕ → ℤ) := fun ω n ↦ X n ω
  let Q : Measure (ℕ → ℤ) := Measure.map ψ P
  let shift : (ℕ → ℤ) → ℕ → ℤ := fun ω j ↦ Stream'.tail ω j
  have htailMeas : Measurable shift := by
    -- The one-step shift is coordinatewise measurable on the path space.
    refine Measurable.of_eval fun i ↦ ?_
    exact measurable_pi_apply (i + 1 : ℕ)
  have hpathStationary : IsStationaryProcess Function.eval Q :=
    hstationary.stationary_pathLaw
  have hshiftLaw :
      ∀ n : ℕ, Measure.map ((shift^[n]) ∘ ψ) P = Q := by
    intro n
    -- After `n` shifts, the path map records the shifted process
    -- `t ↦ X (n + t)`, whose law equals the original one by stationarity.
    calc
      Measure.map ((shift^[n]) ∘ ψ) P = Measure.map (fun ω t ↦ X (n + t) ω) P := by
        apply congrArg (fun f : Ω → ℕ → ℤ ↦ Measure.map f P)
        funext ω t
        exact Stream'.iterate_tail_apply (ψ ω) n t
      _ = Q := by
        simpa [ψ, Q] using (hstationary.identDistrib n).map_eq
  have hNoReturnNull : Q neverReturnsToOrigin = 0 := by
    have hQprob : IsProbabilityMeasure Q :=
      Measure.isProbabilityMeasure_map hpath_meas.aemeasurable
    have hℐle := MeasurableSpace.invariants_le shift
    let A : Set (ℕ → ℤ) := neverReturnsToOrigin
    have htailPresQ : MeasurePreserving shift Q Q :=
      (canonical_process_stationary_iff_measurePreserving_tail Q).mp hpathStationary
    have hQcentered :
        Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] =ᵐ[Q] 0 := by
      -- The source conditional-expectation hypothesis survives pushforward to
      -- the stationary path law.
      simpa [ψ, Q] using
        (pathLawEvalZeroCondExp_ae_eq_zero hpath_meas hX0_integrable hcentered)
    have hEval0_meas :
        AEStronglyMeasurable (fun ξ : ℕ → ℤ ↦ (ξ 0 : ℝ)) Q := by
      exact
        (((measurable_of_countable ((↑) : ℤ → ℝ)).comp
            (measurable_pi_apply 0)).aestronglyMeasurable)
    have hEval0_int : Integrable (fun ξ : ℕ → ℤ ↦ (ξ 0 : ℝ)) Q := by
      refine (integrable_map_measure hEval0_meas
        (by simpa [ψ] using (hstationary.identDistrib 0).aemeasurable_snd)).2 ?_
      exact hX0_integrable
    have hPartialZero :
        ∀ᵐ ξ ∂Q,
          Tendsto (fun n : ℕ ↦ ((pathPartialSum ξ n : ℤ) : ℝ) / n) atTop
            (nhds 0) := by
      have hBirkhoff :
          ∀ᵐ ξ ∂Q,
            Tendsto
              (fun n : ℕ ↦
                birkhoffAverage ℝ shift (fun η : ℕ → ℤ ↦ (η 0 : ℝ)) n ξ)
              atTop
              (nhds ((Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift]) ξ)) :=
        @birkhoffAverage_tendsto_ae_condExp_invariants
          (ℕ → ℤ) inferInstance Q hQprob shift
          (fun η : ℕ → ℤ ↦ (η 0 : ℝ)) htailPresQ hEval0_int
      filter_upwards [hBirkhoff, hQcentered] with ξ hξ hξcentered
      have hξcentered' : Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift] ξ = 0 := by
        simpa using hξcentered
      have hξ' :
          Tendsto
            (fun n : ℕ ↦ ((pathPartialSum ξ n : ℤ) : ℝ) / n)
            atTop
            (nhds ((Q[(fun ξ ↦ (ξ 0 : ℝ)) | MeasurableSpace.invariants shift]) ξ)) := by
        refine hξ.congr' ?_
        exact Filter.Eventually.of_forall fun n ↦ by
          simpa using (birkhoffAverage_evalZero_eq_partialSumDiv ξ n)
      convert hξ' using 1
      simp [hξcentered']
    have hRangeZero :
        ∀ᵐ ξ ∂Q,
          Tendsto (fun n : ℕ ↦ (rangeCount ξ n : ℝ) / n) atTop
            (nhds 0) := by
      filter_upwards [hPartialZero] with ξ hξ
      exact tendsto_rangeCount_div_of_partialSum ξ hξ
    have hCondProbZero :
        (Q⟦A | MeasurableSpace.invariants shift⟧) =ᵐ[Q] 0 := by
      have hRangeCond :
          ∀ᵐ ξ ∂Q,
            Tendsto (fun n : ℕ ↦ (rangeCount ξ n : ℝ) / n) atTop
              (nhds ((Q⟦A | MeasurableSpace.invariants shift⟧) ξ)) :=
        @tendsto_rangeCount_div_ae_condProb_invariants ℤ _ _ _ _ Q hQprob hpathStationary
      filter_upwards [hRangeCond, hRangeZero] with ξ hξCond hξZero
      exact tendsto_nhds_unique hξCond hξZero
    have hIntegralZero :
        ∫ ξ, (Q⟦A | MeasurableSpace.invariants shift⟧) ξ ∂Q = 0 := by
      calc
        ∫ ξ, (Q⟦A | MeasurableSpace.invariants shift⟧) ξ ∂Q = ∫ ξ, (0 : ℝ) ∂Q := by
          exact integral_congr_ae hCondProbZero
        _ = 0 := by simp
    have hTotalProb :
        ∫ ξ, (Q⟦A | MeasurableSpace.invariants shift⟧) ξ ∂Q = Q.real A := by
      calc
        ∫ ξ, (Q⟦A | MeasurableSpace.invariants shift⟧) ξ ∂Q = ∫ ξ, Set.indicator A (fun _ ↦ (1 : ℝ)) ξ ∂Q := by
          exact integral_condExp hℐle
        _ = Q.real A := by
          exact integral_indicator_one (μ := Q) measurableSet_neverReturnsToOrigin
    have hNoReturnReal : Q.real A = 0 := hTotalProb.symm.trans hIntegralZero
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hNoReturnReal
    exact hNoReturnReal.resolve_right (by simp)
  have hShiftedNotNever :
      ∀ n : ℕ, ∀ᵐ ω ∂P, ((shift^[n]) (ψ ω)) ∉ neverReturnsToOrigin := by
    intro n
    -- Each shifted path has the same law `Q`, so the full-measure complement of
    -- the no-return event transfers back along the shifted path map.
    exact
      ae_shiftedPath_not_neverReturnsToOrigin
        n hNoReturnNull (hshiftLaw n)
        ((htailMeas.iterate n).aemeasurable.comp_aemeasurable
          (by simpa [ψ] using (hstationary.identDistrib 0).aemeasurable_snd))
  have hRevisitAe :
      ∀ᵐ ω ∂P, ∀ n : ℕ, ∃ j : ℕ, 0 < j ∧
        pathPartialSum (fun k ↦ X k ω) (n + j) =
          pathPartialSum (fun k ↦ X k ω) n := by
    -- Combine the shifted almost-sure statements before choosing a measurable subset.
    exact ae_revisitCurrentPartialSum_everyShift hShiftedNotNever
  obtain ⟨B, _, hBprob, hBsubsetRevisit⟩ :=
    exists_fullMeasure_subset_revisit hRevisitAe
  have hBsubset : B ⊆ returnsToZeroInfinitelyOften X := by
    intro ω hω
    -- On the measurable full-measure set, the pointwise revisit property is now
    -- available directly, so the deterministic return lemma closes the target event.
    exact
      mem_returnsToZeroInfinitelyOften_of_revisit
        ω (hBsubsetRevisit hω)
  have hLower : 1 ≤ P (returnsToZeroInfinitelyOften X) := by
    calc
      1 = P B := hBprob.symm
      _ ≤ P (returnsToZeroInfinitelyOften X) := P.mono hBsubset
  have hUpper : P (returnsToZeroInfinitelyOften X) ≤ 1 := by
    have hmono : P (returnsToZeroInfinitelyOften X) ≤ P Set.univ :=
      measure_mono (by intro ω hω; exact Set.mem_univ ω)
    simpa using hmono
  exact le_antisymm hUpper hLower

end ProbabilityTheory.RandomWalk
