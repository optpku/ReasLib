/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Data.NNRat.Encodable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Topology.MetricSpace.Polish
public import ReasLib.Probability.Process.PathRegularity

/-!
# Measurability of hitting times and hitting events

For an adapted process on a countable well-founded time order, the event of
ever visiting a measurable target is measurable at the hitting time of a
measurable subset of that target. In particular, hitting a real upper threshold
is a stopping time.

In continuous time, the strict hitting time takes the infimum of all positive
visit times, with value `⊤` if there are none. For an open target in a Polish
Borel space, right-continuous paths with strongly measurable time slices give
a stopping time in the right-continuous natural filtration.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 9 and 21.
-/

public section

namespace MeasureTheory

/-- For an adapted process on a countable well-founded time order, the event of ever
entering a measurable set `t` is measurable at the first hit of a measurable subset
`s ⊆ t` from time `n`. Every finite stopping slice has already witnessed a hit of `t`. -/
theorem Adapted.measurableSet_exists_mem_at_hittingAfter
    {ι Ω E : Type*} [ConditionallyCompleteLinearOrder ι] [WellFoundedLT ι] [Countable ι]
    {m : MeasurableSpace Ω} [MeasurableSpace E] {ℱ : Filtration ι m} {X : ι → Ω → E}
    (hX : Adapted ℱ X) {s t : Set E} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (n : ι) :
    MeasurableSet[(hX.isStoppingTime_hittingAfter (n := n) hs).measurableSpace]
      {ω | ∃ i, X i ω ∈ t} := by
  let hτ := hX.isStoppingTime_hittingAfter (n := n) hs
  refine (hτ.measurableSet _).mpr ⟨?_, ?_⟩
  · have hUnion : {ω | ∃ i, X i ω ∈ t} = ⋃ i, X i ⁻¹' t := by
      ext ω
      simp
    rw [hUnion]
    exact MeasurableSet.iUnion fun i ↦ le_iSup ℱ i _ (hX i ht)
  · intro k
    have hSlice : {ω | hittingAfter X s n ω ≤ k} ⊆ {ω | ∃ i, X i ω ∈ t} := by
      intro ω hω
      obtain ⟨i, _, hi⟩ := hittingAfter_le_iff.mp hω
      exact ⟨i, hst hi⟩
    rw [Set.inter_eq_right.mpr hSlice]
    exact hτ.measurableSet_le k

variable {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] [hWF : WellFoundedLT ι]
  [hCount : Countable ι]
  {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ι m} {X : ι → Ω → ℝ}

/-- The first entrance time of an adapted process into `[K, ∞)` is a stopping time. -/
theorem Adapted.isStoppingTime_leastGE (hX : Adapted ℱ X) (K : ℝ) :
    IsStoppingTime ℱ (leastGE X K) :=
  hX.isStoppingTime_hittingAfter (n := ⊥) (measurableSet_Ici (a := K))

include hWF in
/-- The event that an adapted real-valued process on a countable time index ever
strictly exceeds `c` is measurable in the ambient σ-algebra. -/
theorem Adapted.measurableSet_exists_lt (hX : Adapted ℱ X) (c : ℝ) :
    MeasurableSet {ω | ∃ i, c < X i ω} := by
  have hUnion : {ω | ∃ i, c < X i ω} = ⋃ i, {ω | c < X i ω} := by
    ext ω
    simp
  rw [hUnion]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (hX.measurable (i := i))

include hCount in
/-- If the first entrance time into `[K, ∞)` is finite, the trajectory reaches at least
`K` at the entrance index. -/
theorem exists_ge_of_leastGE_ne_top (K : ℝ) {ω : Ω} (hτne : leastGE X K ω ≠ ⊤) :
    ∃ j, K ≤ X j ω :=
  ⟨(leastGE X K ω).untopA,
    hittingAfter_mem_set_of_ne_top (u := X) (s := Set.Ici K) (n := ⊥) (ω := ω) hτne⟩

/-- For an adapted real-valued process, the event of ever exceeding `K - 5` belongs to
the stopping-time σ-algebra at the first entrance into `[K, ∞)`. -/
theorem Adapted.measurableSet_exists_sub_five_lt_at_leastGE (hX : Adapted ℱ X) (K : ℝ) :
    MeasurableSet[(hX.isStoppingTime_leastGE K).measurableSpace]
      {ω | ∃ i, K - 5 < X i ω} := by
  have hst : Set.Ici K ⊆ Set.Ioi (K - 5) :=
    Set.Ici_subset_Ioi.mpr (sub_lt_self K (by norm_num))
  exact hX.measurableSet_exists_mem_at_hittingAfter measurableSet_Ici measurableSet_Ioi hst ⊥

end MeasureTheory

open MeasureTheory Set Topology
open scoped NNReal ENNReal ProbabilityTheory

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u}
variable {E : Type v}

open scoped Classical in
/-- The strictly positive first hitting time of `A` by `X`, with value `⊤` when the path never
enters `A` after time `0`. -/
@[expose] def strictHittingTime (X : NNReal → Ω → E) (A : Set E) : Ω → WithTop NNReal :=
  fun ω ↦
    if _ : ∃ t : NNReal, 0 < t ∧ X t ω ∈ A then
      ((sInf {t : NNReal | 0 < t ∧ X t ω ∈ A}) : NNReal)
    else
      ⊤

scoped notation:arg "τ_[" X ", " A "]" => strictHittingTime X A

/-- `τ_[X, A] ω = ⊤` exactly when the path avoids `A` at every
strictly positive time. -/
theorem strictHittingTime_eq_top_iff
    (X : NNReal → Ω → E) (A : Set E) (ω : Ω) :
    (τ_[X, A]) ω = ⊤ ↔ ∀ t : NNReal, 0 < t → X t ω ∉ A := by
  classical
  by_cases h : ∃ t : NNReal, 0 < t ∧ X t ω ∈ A
  · rcases h with ⟨t, ht, htA⟩
    have hHit : ∃ t : NNReal, 0 < t ∧ X t ω ∈ A := ⟨t, ht, htA⟩
    constructor
    · intro hτ
      have hne :
          (((sInf {s : NNReal | 0 < s ∧ X s ω ∈ A}) : NNReal) : WithTop NNReal) ≠ ⊤ := by
        simpa using (WithTop.coe_ne_top :
          (((sInf {s : NNReal | 0 < s ∧ X s ω ∈ A}) : NNReal) : WithTop NNReal) ≠ ⊤)
      exact False.elim <| hne <| by simpa [strictHittingTime, hHit] using hτ
    · intro havoid
      exact False.elim (havoid t ht htA)
  · constructor
    · intro _ t ht htA
      exact h ⟨t, ht, htA⟩
    · intro _
      simp [strictHittingTime, h]

/-- If the initial value starts outside `A`, then the strict-positive
hitting time agrees with `hittingAfter X A 0`. -/
theorem strictHittingTime_eq_hittingAfter_of_not_mem_zero
    (X : NNReal → Ω → E) (A : Set E) (ω : Ω) (h0 : X 0 ω ∉ A) :
    strictHittingTime X A ω = hittingAfter X A 0 ω := by
  classical
  have hit_iff (t : NNReal) : (0 < t ∧ X t ω ∈ A) ↔ X t ω ∈ A := by
    refine ⟨And.right, fun ht ↦ ⟨?_, ht⟩⟩
    exact pos_iff_ne_zero.mpr (fun ht0 ↦ h0 (ht0 ▸ ht))
  have hPred : (fun t : NNReal ↦ 0 < t ∧ X t ω ∈ A) =
      (fun t : NNReal ↦ 0 ≤ t ∧ X t ω ∈ A) := by
    funext t
    exact propext ((hit_iff t).trans (and_iff_right (zero_le : 0 ≤ t)).symm)
  rw [strictHittingTime, hittingAfter_def]
  exact congrArg (fun p : NNReal → Prop ↦
    if ∃ t, p t then ((sInf {t | p t} : NNReal) : WithTop NNReal) else ⊤) hPred

/-- `τ_[X, A] ω ≤ t` iff every later horizon `t + ε` contains a
strictly positive hit of `A`. -/
theorem strictHittingTime_le_iff_forall_exists_lt
    {X : NNReal → Ω → E} {A : Set E} {ω : Ω} {t : NNReal} :
    strictHittingTime X A ω ≤ t ↔
      ∀ ε : NNReal, 0 < ε → ∃ s : NNReal, 0 < s ∧ X s ω ∈ A ∧ s < t + ε := by
  classical
  by_cases hHit : ∃ s : NNReal, 0 < s ∧ X s ω ∈ A
  · let S : Set NNReal := {s : NNReal | 0 < s ∧ X s ω ∈ A}
    have hS_nonempty : S.Nonempty := hHit
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.le⟩
    constructor
    · intro hτ ε hε
      have hsInf_lt : sInf S < t + ε := by
        have hsInf_le : sInf S ≤ t := by
          exact WithTop.coe_le_coe.mp <| by
            simpa [strictHittingTime, S, hHit] using hτ
        exact lt_of_le_of_lt hsInf_le (lt_add_of_pos_right _ hε)
      rcases exists_lt_of_csInf_lt hS_nonempty hsInf_lt with ⟨s, hsS, hs_lt⟩
      exact ⟨s, hsS.1, hsS.2, hs_lt⟩
    · intro happrox
      suffices hsInf_le : sInf S ≤ t by
        exact
          by
            simpa [strictHittingTime, S, hHit] using
              (WithTop.coe_le_coe.mpr hsInf_le :
                (((sInf S : NNReal) : WithTop NNReal) ≤ (t : WithTop NNReal)))
      by_contra hsInf_gt
      have hlt : t < sInf S := lt_of_not_ge hsInf_gt
      obtain ⟨r, htr, hrs⟩ := exists_between hlt
      have hε : 0 < r - t := tsub_pos_iff_lt.mpr htr
      obtain ⟨s, hs0, hsA, hs_lt⟩ := happrox (r - t) hε
      have hs_mem : s ∈ S := ⟨hs0, hsA⟩
      have hsInf_le_s : sInf S ≤ s := csInf_le hS_bdd hs_mem
      have hcontr : s < sInf S := by
        calc
          s < t + (r - t) := hs_lt
          _ = r := by rw [add_tsub_cancel_of_le htr.le]
          _ < sInf S := hrs
      exact (not_lt_of_ge hsInf_le_s) hcontr
  · constructor
    · intro hτ
      exfalso
      have htop : strictHittingTime X A ω = ⊤ := by
        simp [strictHittingTime, hHit]
      have ht_ne_top : ((t : NNReal) : WithTop NNReal) ≠ ⊤ := by
        rintro ⟨⟩
      exact ht_ne_top (top_le_iff.mp (by simpa [htop] using hτ))
    · intro happrox
      exfalso
      obtain ⟨s, hs0, hsA, -⟩ := happrox 1 (by norm_num)
      exact hHit ⟨s, hs0, hsA⟩

section Topological

variable [TopologicalSpace E]

/-- After an open hit at time `s`, right continuity produces a
strictly positive rational hit before any later horizon `r`. -/
private theorem exists_nnrat_hit_lt_of_open_of_rightContinuous
    {X : NNReal → Ω → E} (hXrc : HasRightContinuousPaths X) {U : Set E} (hU : IsOpen U)
    {ω : Ω} {s r : NNReal} (hs0 : 0 < s) (hsr : s < r) (hsU : X s ω ∈ U) :
    ∃ q : ℚ≥0, 0 < q ∧ (q : NNReal) < r ∧ X q ω ∈ U := by
  have hPre : {t : NNReal | X t ω ∈ U} ∈ 𝓝[≥] s :=
    (hXrc ω s) (hU.mem_nhds hsU)
  rcases (mem_nhdsGE_iff_exists_mem_Ioc_Ico_subset hsr).1 hPre with ⟨b, hb, hbSub⟩
  obtain ⟨q, hsq, hqb⟩ := exists_rat_btwn (show (s : ℝ) < b by exact_mod_cast hb.1)
  have hq_pos : (0 : ℚ) < q := by
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs0
    exact_mod_cast (hs_pos.trans hsq)
  let qnn : ℚ≥0 := ⟨q, hq_pos.le⟩
  refine ⟨qnn, ?_, ?_, ?_⟩
  · exact NNRat.coe_lt_coe.mp hq_pos
  · exact lt_of_lt_of_le (by exact_mod_cast hqb) hb.2
  · exact hbSub ⟨by exact_mod_cast (le_of_lt hsq), by exact_mod_cast hqb⟩

/-- For a fixed later horizon `u > t`, the event `{τ_[X,U] ≤ t}` is
the countable intersection of rational-hit events strictly before each rational `r ∈ (t, u)`. -/
private theorem strictHittingTime_le_open_event_eq_iInter_iUnion
    {X : NNReal → Ω → E} (hXrc : HasRightContinuousPaths X) {U : Set E} (hU : IsOpen U)
    {t u : NNReal} (htu : t < u) :
    {ω | strictHittingTime X U ω ≤ t} =
      ⋂ r : {r : ℚ≥0 // t < (r : NNReal) ∧ (r : NNReal) < u},
        ⋃ q : {q : ℚ≥0 // 0 < q ∧ (q : NNReal) < (r : NNReal)},
          {ω | X q ω ∈ U} := by
  ext ω
  constructor
  · intro hτ
    refine Set.mem_iInter.2 fun r ↦ ?_
    have hε : 0 < (r : NNReal) - t := tsub_pos_iff_lt.mpr r.2.1
    obtain ⟨s, hs0, hsU, hs_lt⟩ :=
      (strictHittingTime_le_iff_forall_exists_lt (X := X) (A := U) (ω := ω)
        (t := t)).1 hτ ((r : NNReal) - t) hε
    have hsr : s < (r : NNReal) := by
      calc
        s < t + ((r : NNReal) - t) := hs_lt
        _ = (r : NNReal) := by rw [add_tsub_cancel_of_le r.2.1.le]
    rcases exists_nnrat_hit_lt_of_open_of_rightContinuous hXrc hU hs0 hsr hsU with
      ⟨q, hq0, hqr, hqU⟩
    exact Set.mem_iUnion.2 ⟨⟨q, hq0, hqr⟩, hqU⟩
  · intro hApprox
    refine (strictHittingTime_le_iff_forall_exists_lt (X := X) (A := U) (ω := ω)
      (t := t)).2 ?_
    intro ε hε
    obtain ⟨r, htr, hru⟩ :=
      exists_rat_btwn (show (t : ℝ) < min u (t + ε) by
        exact_mod_cast lt_min htu (lt_add_of_pos_right t hε))
    have hr_nonneg : 0 ≤ r := by
      have hr_pos : (0 : ℝ) < r := by
        have ht_nonneg : (0 : ℝ) ≤ t := by
          exact_mod_cast (show (0 : NNReal) ≤ t by positivity)
        linarith
      have hr_pos_rat : (0 : ℚ) < r := by
        exact_mod_cast hr_pos
      exact le_of_lt hr_pos_rat
    let qrat : ℚ≥0 := ⟨r, hr_nonneg⟩
    have hqrat_left : t < (qrat : NNReal) := by
      exact_mod_cast htr
    have hqrat_right : (qrat : NNReal) < u := by
      exact lt_of_lt_of_le (by exact_mod_cast hru) (min_le_left _ _)
    let rSub : {r : ℚ≥0 // t < (r : NNReal) ∧ (r : NNReal) < u} :=
      ⟨qrat, hqrat_left, hqrat_right⟩
    rcases Set.mem_iUnion.1 (Set.mem_iInter.1 hApprox rSub) with ⟨q, hqU⟩
    have hq0 : (0 : NNReal) < q := by
      exact_mod_cast q.2.1
    refine ⟨q, hq0, hqU, ?_⟩
    have hr_lt : (qrat : NNReal) < min u (t + ε) := by
      exact_mod_cast hru
    exact lt_trans q.2.2 (hr_lt.trans_le (min_le_right _ _))

end Topological

section Measurable

variable [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

/-- For an open target set `U`, the strict positive hitting time
`τ_[X, U]` is a stopping time for the right-continuous natural filtration of a
process with strongly measurable time slices and right-continuous paths in a Polish Borel space. -/
theorem strictHittingTime_isStoppingTime_rightCont_of_open
    {X : NNReal → Ω → E} [PolishSpace E] (hXsm : ∀ t, StronglyMeasurable (X t))
    (hXrc : HasRightContinuousPaths X) {U : Set E} (hU : IsOpen U) :
    IsStoppingTime (Filtration.rightCont (Filtration.natural X hXsm)) (τ_[X, U]) := by
  let ℱX : Filtration NNReal inferInstance := Filtration.natural X hXsm
  have hStrong : StronglyAdapted ℱX X := Filtration.stronglyAdapted_natural hXsm
  intro t
  change MeasurableSet[(Filtration.rightCont ℱX) t] {ω | strictHittingTime X U ω ≤ t}
  rw [ℱX.rightCont_eq t]
  have hMeas :
      ∀ u > t, MeasurableSet[ℱX u] {ω | strictHittingTime X U ω ≤ t} := by
    intro u htu
    rw [strictHittingTime_le_open_event_eq_iInter_iUnion hXrc hU htu]
    refine MeasurableSet.iInter fun r ↦ MeasurableSet.iUnion fun q ↦ ?_
    have hq_le_u : (q : NNReal) ≤ u := (lt_trans q.2.2 r.2.2).le
    have hmeas : StronglyMeasurable[ℱX u] (fun ω ↦ X (q : NNReal) ω) := by
      exact hStrong.stronglyMeasurable_le (i := (q : NNReal)) (j := u) hq_le_u
    exact hmeas.measurable hU.measurableSet
  exact MeasurableSpace.measurableSet_iInf.mpr fun u ↦
    MeasurableSpace.measurableSet_iInf.mpr (hMeas u)

/-- For a right-continuous process with strongly measurable time slices in a Polish Borel
space, the event that the strictly positive hitting time of an open set is at most `t` is
measurable at time `t` in the right-continuous natural filtration. -/
theorem measurableSet_strictHittingTime_le_of_open
    {X : NNReal → Ω → E} [PolishSpace E] (hXsm : ∀ t, StronglyMeasurable (X t))
    (hXrc : HasRightContinuousPaths X) {U : Set E} (hU : IsOpen U) (t : NNReal) :
    MeasurableSet[(Filtration.rightCont (Filtration.natural X hXsm)) t]
      {ω | strictHittingTime X U ω ≤ t} := by
  exact (strictHittingTime_isStoppingTime_rightCont_of_open hXsm hXrc hU).measurableSet_le t

end Measurable

end ProbabilityTheory
