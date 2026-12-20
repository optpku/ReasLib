/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Instances.ZMod
public import ReasLib.Probability.Process.RandomMapping
public import ReasLib.Probability.Martingale.Basic
public import ReasLib.Probability.PMF.Uniform
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import ReasLib.Probability.Independence.InfinitePi
import ReasLib.Topology.Sequences.NatCast

/-!
# The voter model on a finite torus

At each step a site and a coordinate direction are chosen uniformly, and the
site copies the opinion of its neighbor in that direction. The number of sites
holding opinion `true` is a bounded martingale. Repeated occurrence of every
update choice forces eventual consensus almost surely. The probability of
consensus on either opinion is its initial fraction of the sites.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 11.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory.VoterModel

/-- The finite `d`-dimensional discrete torus of side length `L`, modeling the voter sites
`{0, ..., L - 1}^d` with periodic boundary conditions. The dimension is taken to be positive so
that the nearest-neighbor choice set is nonempty. -/
abbrev Site (d : ℕ+) (L : ℕ+) := Fin d → ZMod L

/-- A voter configuration assigns one of the two opinions `false = 0` or `true = 1` to each site
of the finite torus. -/
abbrev Config (d : ℕ+) (L : ℕ+) := Site d L → Bool

/-- A nearest-neighbor choice on the torus: pick one coordinate direction together with a sign,
where `true` means the positive step and `false` means the negative step. -/
abbrev Direction (d : ℕ+) := Fin d × Bool

/-- The combined update choice `(I_n, N_n)` of the textbook voter model: a site to be updated and
one of its `2d` nearest-neighbor directions. -/
abbrev UpdateChoice (d : ℕ+) (L : ℕ+) := Site d L × Direction d

/-- A trajectory of the finite voter model is a sequence of update choices, one for each discrete
time step. -/
abbrev Trajectory (d : ℕ+) (L : ℕ+) := ℕ → UpdateChoice d L

/-- The i.i.d. driving measure of the finite voter model: at each time step, the update choice is
uniform on the finite set of all site-direction pairs. -/
noncomputable abbrev trajectoryMeasure (d : ℕ+) (L : ℕ+) : Measure (Trajectory d L) :=
  Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformOnFintype (UpdateChoice d L)).toMeasure

/-- The unanimous voter configuration with common opinion `b` at every site. -/
@[expose] def unanimous (d : ℕ+) (L : ℕ+) (b : Bool) : Config d L :=
  fun _ ↦ b

/-- The torus neighbor obtained from site `i` by moving one step in the chosen coordinate
direction, with addition taken modulo `L`. -/
@[expose] def neighbor {d : ℕ+} {L : ℕ+} (i : Site d L)
    (u : Direction d) : Site d L :=
  Function.update i u.1 (if u.2 then i u.1 + 1 else i u.1 - 1)

/-- One discrete update of the voter model: only the chosen site changes, adopting the opinion of
the chosen nearest neighbor. -/
@[expose] def step {d : ℕ+} {L : ℕ+} (x : Config d L) (i : Site d L)
    (u : Direction d) : Config d L :=
  fun j ↦ if j = i then x (neighbor i u) else x j

/-- The voter-model configuration process started from `x₀`, with `0`-based indexing of the
driving update choices. Thus the choice `ω n` produces the update from time `n` to time `n + 1`. -/
@[expose] def process {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    ℕ → Trajectory d L → Config d L :=
  stochasticMatrixTrajectory (fun n ω x ↦ step x (ω n).1 (ω n).2) x0

/-- At time zero the voter model is in the deterministic initial configuration. -/
@[simp] theorem process_zero {d L : ℕ+} (x0 : Config d L) (ω : Trajectory d L) :
    process x0 0 ω = x0 := rfl

/-- At time `n + 1` the process applies the update choice `ω n` to its time-`n` configuration. -/
theorem process_succ {d L : ℕ+} (x0 : Config d L) (n : ℕ) (ω : Trajectory d L) :
    process x0 (n + 1) ω = step (process x0 n ω) (ω n).1 (ω n).2 := rfl

/-- The total number of voters holding opinion `1` in a configuration, viewed as a real number. -/
@[expose] def opinionCount {d : ℕ+} {L : ℕ+} (x : Config d L) : ℝ :=
  ∑ i, if x i then (1 : ℝ) else 0

/-- The opinion-count process `M_n`, obtained by summing the current `1`-opinions of the voter
configuration. -/
@[expose] def opinionCountProcess {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    ℕ → Trajectory d L → ℝ :=
  fun n ω ↦ opinionCount (process x0 n ω)

/-- The event that the voter model eventually gets absorbed in the unanimous configuration with
common opinion `b`. -/
@[expose] def eventuallyConstantOpinion {d : ℕ+} {L : ℕ+} (x0 : Config d L) (b : Bool) :
    Set (Trajectory d L) :=
  {ω | ∃ n0 : ℕ, ∀ n ≥ n0, process x0 n ω = unanimous d L b}

/-- The event that the voter model eventually reaches consensus on one of the two opinions. -/
@[expose] def eventuallyConsensus {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    Set (Trajectory d L) :=
  {ω | ∃ b : Bool, ω ∈ eventuallyConstantOpinion x0 b}

/-- The lagged update-choice process whose natural filtration at time `n` is generated by the
textbook update choices `(I_k, N_k)` with `k < n`. The initial time `0` is represented by a
constant dummy value so that `Filtration.natural` has the correct one-step shift. -/
@[expose] def updateHistory {d : ℕ+} {L : ℕ+} :
    ℕ → Trajectory d L → UpdateChoice d L
  | 0 => fun _ ↦ default
  | n + 1 => Function.eval n

/-- Each time coordinate of the lagged voter-model update history is strongly measurable. -/
theorem stronglyMeasurable_updateHistory {d : ℕ+} {L : ℕ+} (n : ℕ) :
    StronglyMeasurable (updateHistory n : Trajectory d L → UpdateChoice d L) := by
  cases n with
  | zero =>
      simpa [updateHistory] using
        (stronglyMeasurable_const :
          StronglyMeasurable
            (fun _ : Trajectory d L ↦ (default : UpdateChoice d L)))
  | succ n =>
      simpa [updateHistory] using
        (measurable_pi_apply n).stronglyMeasurable

/-- Each raw update coordinate evaluation `ω ↦ ω n` is strongly
measurable on the voter-trajectory space. -/
theorem stronglyMeasurable_eval {d : ℕ+} {L : ℕ+} (n : ℕ) :
    StronglyMeasurable (Function.eval n : Trajectory d L → UpdateChoice d L) := by
  simpa using (measurable_pi_apply n).stronglyMeasurable

/-- Updating site `i` changes the opinion count only through the old
opinion at `i` and the copied opinion at `neighbor i u`. -/
theorem opinionCount_step {d : ℕ+} {L : ℕ+} (x : Config d L)
    (i : Site d L) (u : Direction d) :
    opinionCount (step x i u) =
      opinionCount x - (if x i then (1 : ℝ) else 0) +
        (if x (neighbor i u) then (1 : ℝ) else 0) := by
  classical
  have hErase :
      Finset.sum (Finset.univ.erase i) (fun j ↦ if x j then (1 : ℝ) else 0) =
        opinionCount x - (if x i then (1 : ℝ) else 0) := by
    calc
      Finset.sum (Finset.univ.erase i) (fun j ↦ if x j then (1 : ℝ) else 0)
          = Finset.sum (Finset.univ.erase i) (fun j ↦ if x j then (1 : ℝ) else 0) +
              (if x i then (0 : ℝ) else 0) := by
              split_ifs <;> ring
      _ = Finset.sum (Finset.univ.erase i) (fun j ↦ if x j then (1 : ℝ) else 0) +
            (if x i then (1 : ℝ) else 0) - (if x i then (1 : ℝ) else 0) := by
            split_ifs <;> ring
      _ = opinionCount x - (if x i then (1 : ℝ) else 0) := by
            rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), opinionCount]
  -- Proof comment: split the sum into the updated site `i` and the untouched sites.
  calc
    opinionCount (step x i u) =
        Finset.sum (Finset.univ.erase i)
            (fun j ↦ if step x i u j then (1 : ℝ) else 0) +
          (if step x i u i then (1 : ℝ) else 0) := by
      rw [opinionCount, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    _ =
        Finset.sum (Finset.univ.erase i) (fun j ↦ if x j then (1 : ℝ) else 0) +
          (if x (neighbor i u) then (1 : ℝ) else 0) := by
      have hSum :
          Finset.sum (Finset.univ.erase i) (fun j ↦ if step x i u j then (1 : ℝ) else 0) =
            Finset.sum (Finset.univ.erase i) (fun j ↦ if x j then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [step, hji]
      have hSite :
          (if step x i u i then (1 : ℝ) else 0) =
            (if x (neighbor i u) then (1 : ℝ) else 0) := by
        simp [step]
      rw [hSum, hSite]
    _ =
        opinionCount x - (if x i then (1 : ℝ) else 0) +
          (if x (neighbor i u) then (1 : ℝ) else 0) := by
      rw [hErase]

/-- For a fixed nearest-neighbor direction, the torus map
`i ↦ neighbor i u` is a permutation of the voter sites. -/
theorem neighbor_bijective {d : ℕ+} {L : ℕ+} (u : Direction d) :
    Function.Bijective (fun i : Site d L ↦ neighbor i u) := by
  let uOpp : Direction d := (u.1, !u.2)
  -- Proof comment: stepping once in direction `u` and then once in the opposite direction
  -- restores each coordinate of the torus site.
  have hLeft :
      Function.LeftInverse (fun i : Site d L ↦ neighbor i uOpp)
        (fun i : Site d L ↦ neighbor i u) := by
    intro i
    ext j
    by_cases hj : j = u.1
    · subst hj
      by_cases hu : u.2
      · simp [neighbor, uOpp, hu]
      · simp [neighbor, uOpp, hu]
    · simp [neighbor, uOpp, hj]
  have hRight :
      Function.RightInverse (fun i : Site d L ↦ neighbor i uOpp)
        (fun i : Site d L ↦ neighbor i u) := by
    intro i
    ext j
    by_cases hj : j = u.1
    · subst hj
      by_cases hu : u.2
      · simp [neighbor, uOpp, hu]
      · simp [neighbor, uOpp, hu]
    · simp [neighbor, uOpp, hj]
  exact ⟨hLeft.injective, hRight.surjective⟩

/-- Summing a configuration after a fixed torus shift gives the same
total number of opinion-`1` sites. -/
private theorem sum_opinion_neighbor {d : ℕ+} {L : ℕ+} (x : Config d L)
    (u : Direction d) :
    ∑ i : Site d L, (if x (neighbor i u) then (1 : ℝ) else 0) =
      opinionCount x := by
  -- Proof comment: reindex the sum along the torus permutation `i ↦ neighbor i u`.
  simpa [opinionCount] using
    Fintype.sum_bijective
      (fun i : Site d L ↦ neighbor i u)
      (neighbor_bijective u)
      (fun i : Site d L ↦ if x (neighbor i u) then (1 : ℝ) else 0)
      (fun i : Site d L ↦ if x i then (1 : ℝ) else 0)
      (fun _ ↦ rfl)

/-- Averaging one voter-model update over all update choices preserves
the total opinion count. -/
theorem sum_opinionCount_step {d : ℕ+} {L : ℕ+} (x : Config d L) :
    ∑ c : UpdateChoice d L, opinionCount (step x c.1 c.2) =
      Fintype.card (UpdateChoice d L) * opinionCount x := by
  classical
  -- Proof comment: sum first over the site index for a fixed direction, where the negative and
  -- shifted positive contributions cancel after reindexing by the torus permutation.
  have hDirection (u : Direction d) :
      ∑ i : Site d L, opinionCount (step x i u) =
        Fintype.card (Site d L) * opinionCount x := by
    calc
      ∑ i : Site d L, opinionCount (step x i u)
          = ∑ i : Site d L,
              (opinionCount x - (if x i then (1 : ℝ) else 0) +
                (if x (neighbor i u) then (1 : ℝ) else 0)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [opinionCount_step]
      _ = (∑ _i : Site d L, opinionCount x) -
            ∑ i : Site d L, (if x i then (1 : ℝ) else 0) +
            ∑ i : Site d L, (if x (neighbor i u) then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = Fintype.card (Site d L) * opinionCount x - opinionCount x +
            opinionCount x := by
            rw [sum_opinion_neighbor]
            simp [opinionCount]
      _ = Fintype.card (Site d L) * opinionCount x := by ring
  calc
    ∑ c : UpdateChoice d L, opinionCount (step x c.1 c.2)
        = ∑ u : Direction d, ∑ i : Site d L,
            opinionCount (step x i u) := by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_comm
    _ = ∑ _u : Direction d, Fintype.card (Site d L) * opinionCount x := by
          refine Finset.sum_congr rfl ?_
          intro u hu
          exact hDirection u
    _ = Fintype.card (UpdateChoice d L) * opinionCount x := by
          simp [UpdateChoice, mul_assoc, mul_comm]

/-- Every unanimous configuration is fixed by a single voter-model
update. -/
theorem step_unanimous {d : ℕ+} {L : ℕ+} (b : Bool) (i : Site d L)
    (u : Direction d) :
    step (unanimous d L b) i u = unanimous d L b := by
  -- A unanimous state already agrees with each chosen neighbor, so the update is trivial.
  ext j
  by_cases hji : j = i
  · simp [step, unanimous, hji]
  · simp [step, unanimous, hji]

/-- The opinion count is bounded between `0` and the number of sites. -/
theorem opinionCount_nonneg_le_card {d : ℕ+} {L : ℕ+} (x : Config d L) :
    0 ≤ opinionCount x ∧ opinionCount x ≤ Fintype.card (Site d L) := by
  classical
  constructor
  · -- Each summand in the count is either `0` or `1`.
    refine Finset.sum_nonneg ?_
    intro i hi
    split <;> norm_num
  · -- Compare each summand with `1` and sum the pointwise bounds.
    calc
      opinionCount x = ∑ i : Site d L, if x i then (1 : ℝ) else 0 := rfl
      _ ≤ ∑ _i : Site d L, (1 : ℝ) := by
        refine Finset.sum_le_sum ?_
        intro i hi
        split <;> norm_num
      _ = Fintype.card (Site d L) := by simp

/-- A unanimous opinion-`b` configuration has either `0` or the full
number of opinion-`1` sites, according to `b`. -/
theorem opinionCount_unanimous {d : ℕ+} {L : ℕ+} (b : Bool) :
    opinionCount (unanimous d L b) =
      if b then Fintype.card (Site d L) else 0 := by
  -- All summands are identical in a unanimous configuration.
  by_cases hb : b
  · simp [unanimous, opinionCount, hb]
  · simp [unanimous, opinionCount, hb]

/-- Eventual consensus is exactly eventual absorption in one of the two
unanimous configurations. -/
theorem eventuallyConsensus_eq_union {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    eventuallyConsensus x0 =
      eventuallyConstantOpinion x0 false ∪ eventuallyConstantOpinion x0 true := by
  ext ω
  -- Expand the Boolean-valued consensus choice into its two possible values.
  simp [eventuallyConsensus, Set.mem_union]

/-- The two unanimous absorption events are disjoint. -/
theorem disjoint_eventuallyConstantOpinion {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    Disjoint (eventuallyConstantOpinion x0 false) (eventuallyConstantOpinion x0 true) := by
  refine Set.disjoint_left.2 ?_
  intro ω hFalse hTrue
  rcases hFalse with ⟨nFalse, hnFalse⟩
  rcases hTrue with ⟨nTrue, hnTrue⟩
  -- Compare the two alleged eventual values at a common late time.
  have hEq :
      unanimous d L false = unanimous d L true := by
    let n := max nFalse nTrue
    exact (hnFalse n (le_max_left _ _)).symm.trans (hnTrue n (le_max_right _ _))
  have hBool : (false : Bool) = true := by
    simpa [unanimous] using
      congrArg (fun x => x (default : Site d L)) hEq
  cases hBool

/-- After discarding the dummy time-`0` coordinate, the natural
filtration of the lagged update history agrees with the natural filtration of the raw update
choices. -/
theorem natural_updateHistory_succ {d : ℕ+} {L : ℕ+} (n : ℕ) :
    (Filtration.natural updateHistory stronglyMeasurable_updateHistory (n + 1) :
      MeasurableSpace (Trajectory d L)) =
      Filtration.natural
        (Function.eval : ℕ → Trajectory d L → UpdateChoice d L)
        (fun k ↦ stronglyMeasurable_eval (d := d) (L := L) k) n := by
  -- Proof comment: unfold the two natural filtrations, split off the dummy time-`0` history
  -- coordinate, and simplify it to `⊥`.
  simp only [Filtration.natural]
  rw [← sup_iSup_nat_succ
    (fun j : ℕ ↦
      ⨆ _h : j ≤ n + 1,
        MeasurableSpace.comap
          (updateHistory j : Trajectory d L → UpdateChoice d L) inferInstance)]
  simp [updateHistory]

/-- The time-`0` sigma-algebra of the lagged update history is trivial,
because the zeroth history coordinate is the constant dummy update choice. -/
theorem natural_updateHistory_zero {d : ℕ+} {L : ℕ+} :
    (Filtration.natural updateHistory stronglyMeasurable_updateHistory 0 :
      MeasurableSpace (Trajectory d L)) = ⊥ := by
  -- Proof comment: at time `0`, the natural filtration is generated only by the constant dummy
  -- history coordinate, whose comap sigma-algebra is `⊥`.
  simp [Filtration.natural, updateHistory]

/-- The cylinder event `{ω | ω n = c}` is measurable in the voter-model
trajectory space. -/
theorem measurableSet_updateChoice {d : ℕ+} {L : ℕ+} (c : UpdateChoice d L) (n : ℕ) :
    MeasurableSet {ω : Trajectory d L | ω n = c} := by
  -- Proof comment: fixing one coordinate in the product space gives a measurable cylinder set.
  change MeasurableSet ((Function.eval n : Trajectory d L → UpdateChoice d L) ⁻¹' {c})
  exact measurableSet_preimage (measurable_pi_apply n) (measurableSet_singleton c)

/-- The coordinate cylinder events `{ω | ω n = c}` form an independent
family under the i.i.d. product law of update choices. -/
theorem iIndepSet_updateChoice {d : ℕ+} {L : ℕ+} (c : UpdateChoice d L) :
    iIndepSet (fun n ↦ {ω : Trajectory d L | ω n = c}) (trajectoryMeasure d L) := by
  -- Proof comment: the coordinate evaluations on the infinite product space are independent, and
  -- each cylinder event `{ω | ω n = c}` is the preimage of a singleton under the `n`th
  -- coordinate map.
  exact iIndepSet_eval_preimage_infinitePi_toMeasure
    (PMF.uniformOnFintype (UpdateChoice d L)) (fun _ ↦ {c})

/-- The uniform product law gives each single update choice the same
one-step `ENNReal`-mass. -/
noncomputable def updateChoiceMass (d : ℕ+) (L : ℕ+) : ENNReal :=
  (((Fintype.card (UpdateChoice d L) : ℕ) : ENNReal)⁻¹)

/-- The real-valued mass of a single update choice under the uniform
driving law. -/
noncomputable def updateChoiceMassReal (d : ℕ+) (L : ℕ+) : ℝ :=
  (updateChoiceMass d L).toReal

/-- Every fixed update choice has the same one-step probability under
the uniform voter-model driving law. -/
theorem measure_updateChoice {d : ℕ+} {L : ℕ+} (c : UpdateChoice d L)
    (n : ℕ) :
    trajectoryMeasure d L {ω : Trajectory d L | ω n = c} =
      updateChoiceMass d L := by
  -- Proof comment: evaluate the cylinder event by pushing the product measure forward to the
  -- `n`th coordinate, where it becomes the uniform law on update choices.
  let μ : Measure (Trajectory d L) := trajectoryMeasure d L
  have h :
      MeasurePreserving (Function.eval n) μ
        ((PMF.uniformOnFintype (UpdateChoice d L)).toMeasure) := by
    simpa [μ, trajectoryMeasure] using
      measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ (PMF.uniformOnFintype (UpdateChoice d L)).toMeasure) n
  calc
    μ {ω : Trajectory d L | ω n = c}
        = ((PMF.uniformOnFintype (UpdateChoice d L)).toMeasure) {c} := by
            rw [← h.map_eq]
            symm
            exact Measure.map_apply h.measurable (measurableSet_singleton c)
    _ = updateChoiceMass d L := by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
          simp [PMF.uniformOnFintype_apply, updateChoiceMass]

/-- The indicator of a fixed update choice has mean
`(card (UpdateChoice d L))⁻¹`. -/
private theorem integral_updateChoiceIndicator {d : ℕ+} {L : ℕ+} (c : UpdateChoice d L)
    (n : ℕ) :
    ∫ ω, (if ω n = c then (1 : ℝ) else 0) ∂ trajectoryMeasure d L =
      updateChoiceMassReal d L := by
  -- Proof comment: this is the integral of the indicator of the measurable cylinder event
  -- `{ω | ω n = c}`, hence it equals that event's probability.
  let s : Set (Trajectory d L) := {ω : Trajectory d L | ω n = c}
  have hIndicator :
      (fun ω : Trajectory d L ↦ if ω n = c then (1 : ℝ) else 0) =
        s.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : ω n = c
    · change (if ω ∈ s then (1 : ℝ) else 0) = s.indicator (fun _ ↦ (1 : ℝ)) ω
      simp [s, hω]
    · change (if ω ∈ s then (1 : ℝ) else 0) = s.indicator (fun _ ↦ (1 : ℝ)) ω
      simp [s, hω]
  calc
    ∫ ω, (if ω n = c then (1 : ℝ) else 0) ∂ trajectoryMeasure d L
        = ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂ trajectoryMeasure d L := by
            rw [hIndicator]
    _ = (trajectoryMeasure d L).real s := by
          exact integral_indicator_one (μ := trajectoryMeasure d L)
            (measurableSet_updateChoice c n)
    _ = (updateChoiceMass d L).toReal := by
          rw [Measure.real_def, measure_updateChoice]
    _ = updateChoiceMassReal d L := by
          rfl

/-- Conditioning the next update-choice indicator on the raw past
coordinate filtration returns the uniform mean `(card (UpdateChoice d L))⁻¹`. -/
private theorem condExp_updateChoiceIndicator_raw {d : ℕ+} {L : ℕ+} (n : ℕ)
    (c : UpdateChoice d L) :
    (trajectoryMeasure d L)[(fun ω ↦
      if ω (n + 1) = c then (1 : ℝ) else 0) |
      Filtration.natural
        (Function.eval : ℕ → Trajectory d L → UpdateChoice d L)
        (fun k ↦ stronglyMeasurable_eval (d := d) (L := L) k) n]
        =ᵐ[(trajectoryMeasure d L)]
      fun _ ↦ updateChoiceMassReal d L := by
  let f : Trajectory d L → ℝ := fun ω ↦
    if ω (n + 1) = c then (1 : ℝ) else 0
  have hf :
      StronglyMeasurable[
        MeasurableSpace.comap
          (Function.eval (n + 1) : Trajectory d L → UpdateChoice d L)
          inferInstance] f := by
    -- Proof comment: `f` is a measurable function of the single fresh coordinate `ω (n + 1)`.
    have hIndicator :
        StronglyMeasurable (fun x : UpdateChoice d L ↦ if x = c then (1 : ℝ) else 0) := by
      exact StronglyMeasurable.of_discrete
    have hEval : Measurable[
        MeasurableSpace.comap
          (Function.eval (n + 1) : Trajectory d L → UpdateChoice d L) inferInstance]
        (Function.eval (n + 1) : Trajectory d L → UpdateChoice d L) :=
      measurable_iff_comap_le.mpr le_rfl
    exact hIndicator.comp_measurable hEval
  have hCond :
      (trajectoryMeasure d L)[f |
        Filtration.natural
          (Function.eval : ℕ → Trajectory d L → UpdateChoice d L)
          (fun k ↦ stronglyMeasurable_eval (d := d) (L := L) k) n]
        =ᵐ[(trajectoryMeasure d L)] fun _ ↦ ∫ ω, f ω ∂ trajectoryMeasure d L := by
    have hIndep :
        Indep
          (MeasurableSpace.comap
            (Function.eval (n + 1) : Trajectory d L → UpdateChoice d L) inferInstance)
          (Filtration.natural
            (Function.eval : ℕ → Trajectory d L → UpdateChoice d L)
            (fun k ↦ stronglyMeasurable_eval (d := d) (L := L) k) n)
          (trajectoryMeasure d L) := by
      suffices
          Indep
            (⨆ k ∈ ({n + 1} : Set ℕ),
              MeasurableSpace.comap
                (Function.eval k : Trajectory d L → UpdateChoice d L) inferInstance)
            (⨆ k ∈ {k : ℕ | k ≤ n},
              MeasurableSpace.comap
                (Function.eval k : Trajectory d L → UpdateChoice d L) inferInstance)
            (trajectoryMeasure d L) by
        simpa [Filtration.natural, iSup_singleton] using this
      exact indep_iSup_of_disjoint
        (fun k ↦ (measurable_pi_apply k).comap_le)
        (iIndep_eval_infinitePi_toMeasure (PMF.uniformOnFintype (UpdateChoice d L)))
        (by simp)
    exact MeasureTheory.condExp_indep_eq
      (hle₁ := (measurable_pi_apply (n + 1)).comap_le)
      (hle₂ := Filtration.le _ _)
      hf
      hIndep
  -- Proof comment: the resulting integral is exactly the uniform mean of the indicator.
  have hInt :
      ∫ ω, f ω ∂ trajectoryMeasure d L = updateChoiceMassReal d L := by
    simpa [f] using
      integral_updateChoiceIndicator (d := d) (L := L) (c := c) (n := n + 1)
  have hConst :
      (fun _ : Trajectory d L ↦ ∫ ω, f ω ∂ trajectoryMeasure d L) =
        fun _ ↦ updateChoiceMassReal d L := by
    funext _
    exact hInt
  refine hCond.trans ?_
  exact Filter.EventuallyEq.of_eq hConst

/-- Conditioning the `n`th update-choice indicator on the textbook
history filtration also returns the uniform mean `(card (UpdateChoice d L))⁻¹`. -/
theorem condExp_updateChoiceIndicator {d : ℕ+} {L : ℕ+} (n : ℕ)
    (c : UpdateChoice d L) :
    (trajectoryMeasure d L)[(fun ω ↦
      if ω n = c then (1 : ℝ) else 0) |
      Filtration.natural updateHistory stronglyMeasurable_updateHistory n]
        =ᵐ[(trajectoryMeasure d L)] fun _ ↦
          updateChoiceMassReal d L := by
  cases n with
  | zero =>
      rw [natural_updateHistory_zero]
      -- Proof comment: at time `0` the history filtration is trivial, so the conditional
      -- expectation is the constant mean of the time-`0` indicator.
      have hBot :
          (trajectoryMeasure d L)[(fun ω : Trajectory d L ↦
            if ω 0 = c then (1 : ℝ) else 0) | (⊥ : MeasurableSpace (Trajectory d L))]
            =ᵐ[(trajectoryMeasure d L)]
              fun _ ↦ ∫ ω : Trajectory d L, (if ω 0 = c then (1 : ℝ) else 0)
                ∂ trajectoryMeasure d L := by
        exact Filter.EventuallyEq.of_eq
          (MeasureTheory.condExp_bot (μ := trajectoryMeasure d L)
            (f := fun ω : Trajectory d L ↦ if ω 0 = c then (1 : ℝ) else 0))
      have hInt :
          ∫ ω : Trajectory d L, (if ω 0 = c then (1 : ℝ) else 0)
              ∂ trajectoryMeasure d L =
            updateChoiceMassReal d L := by
        simpa using integral_updateChoiceIndicator (d := d) (L := L) (c := c) (n := 0)
      have hConst :
          (fun _ : Trajectory d L ↦
            ∫ ω : Trajectory d L, (if ω 0 = c then (1 : ℝ) else 0)
              ∂ trajectoryMeasure d L) =
            fun _ ↦ updateChoiceMassReal d L := by
        funext _
        exact hInt
      refine hBot.trans ?_
      exact Filter.EventuallyEq.of_eq hConst
  | succ n =>
      rw [natural_updateHistory_succ]
      simpa using condExp_updateChoiceIndicator_raw (n := n) c

/-- Every fixed update choice occurs infinitely often almost surely
under the i.i.d. voter-model driving law. -/
theorem ae_mem_limsup_updateChoice {d : ℕ+} {L : ℕ+} (c : UpdateChoice d L) :
    ∀ᵐ ω ∂ (trajectoryMeasure d L),
      ω ∈ Filter.limsup (fun n ↦ {ω : Trajectory d L | ω n = c}) Filter.atTop := by
  let μ : Measure (Trajectory d L) := trajectoryMeasure d L
  let p : ENNReal := updateChoiceMass d L
  have hCardNeTop : (Fintype.card (UpdateChoice d L) : ENNReal) ≠ ⊤ := by
    exact ENNReal.natCast_ne_top _
  have hp_ne_zero : p ≠ 0 := by
    simpa [p, updateChoiceMass] using ENNReal.inv_ne_zero.mpr hCardNeTop
  have hSeries :
      (∑' n, μ ({ω : Trajectory d L | ω n = c})) = ⊤ := by
    have hConst :
        ∀ n, μ ({ω : Trajectory d L | ω n = c}) = p := by
      intro n
      simp [μ, p, measure_updateChoice]
    simpa [hConst] using
      (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := p) hp_ne_zero)
  -- Proof comment: the singleton cylinder events are independent and have a divergent total mass,
  -- so the second Borel-Cantelli lemma yields almost-sure membership in the limsup event.
  exact
    (MeasureTheory.mem_ae_iff_prob_eq_one
      (MeasurableSet.measurableSet_limsup (measurableSet_updateChoice c))).2
      (ProbabilityTheory.measure_limsup_eq_one
        (μ := μ)
        (s := fun n ↦ {ω : Trajectory d L | ω n = c})
        (measurableSet_updateChoice c)
        (iIndepSet_updateChoice c)
        hSeries)

/-- A one-step voter update preserves the total number of opinion-`1`
sites exactly when the update leaves the whole configuration unchanged. -/
theorem step_eq_self_iff_opinionCount_eq {d : ℕ+} {L : ℕ+} (x : Config d L)
    (i : Site d L) (u : Direction d) :
    step x i u = x ↔
      opinionCount (step x i u) = opinionCount x := by
  constructor
  · intro hStep
    simp [hStep]
  · intro hCount
    -- Proof comment: the explicit one-step count formula forces the copied opinion to equal the
    -- old opinion at the updated site, so the whole update is the identity.
    have hFormula := opinionCount_step x i u
    rw [hCount] at hFormula
    have hCopied :
        x (neighbor i u) = x i := by
      by_cases hi : x i
      · by_cases hNeighbor : x (neighbor i u)
        · simp [hi, hNeighbor]
        · exfalso
          have : (1 : ℝ) = 0 := by
            simpa [hi, hNeighbor] using hFormula.symm
          norm_num at this
      · by_cases hNeighbor : x (neighbor i u)
        · exfalso
          have : (0 : ℝ) = 1 := by
            simpa [hi, hNeighbor] using hFormula.symm
          norm_num at this
        · simp [hi, hNeighbor]
    ext j
    by_cases hji : j = i
    · subst hji
      simp [step, hCopied]
    · simp [step, hji]

/-- After `n + 1` raw update coordinates are revealed, the voter-model
configuration at time `n + 1` is measurable with respect to that raw-coordinate natural
filtration. -/
private theorem adapted_process_raw {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    Adapted
      (Filtration.natural
        (Function.eval : ℕ → Trajectory d L → UpdateChoice d L)
        (fun k ↦ stronglyMeasurable_eval (d := d) (L := L) k))
      (fun n ω ↦ process x0 (n + 1) ω) := by
  let ℱ : Filtration ℕ _ :=
    Filtration.natural
      (Function.eval : ℕ → Trajectory d L → UpdateChoice d L)
      (fun k ↦ stronglyMeasurable_eval (d := d) (L := L) k)
  let U : ℕ → Trajectory d L → UpdateChoice d L := Function.eval
  let hEvalAdapted :
      Adapted ℱ U :=
    (Filtration.stronglyAdapted_natural
      (u := U)
      (hum := fun k ↦ stronglyMeasurable_eval (d := d) (L := L) k)).adapted
  intro n
  induction n with
  | zero =>
      have hStep :
          Measurable
            (fun y : UpdateChoice d L ↦ step x0 y.1 y.2) :=
        measurable_of_finite _
      change Measurable[ℱ 0] (fun ω : Trajectory d L ↦ process x0 1 ω)
      simp only [process_succ, process_zero]
      exact hStep.comp (hEvalAdapted 0)
  | succ n ih =>
      have hStep :
          Measurable
            (fun y : Config d L × UpdateChoice d L ↦
              step y.1 y.2.1 y.2.2) :=
        measurable_of_finite _
      have ih' :
          Measurable[ℱ (n + 1)] (fun ω : Trajectory d L ↦ process x0 (n + 1) ω) :=
        ih.mono (ℱ.mono (Nat.le_succ n)) le_rfl
      have hEvalMeas :
          Measurable[ℱ (n + 1)] (fun ω : Trajectory d L ↦ ω (n + 1)) := by
        simpa [U] using hEvalAdapted (n + 1)
      have hPair :
          Measurable[ℱ (n + 1)]
            (fun ω : Trajectory d L ↦ (process x0 (n + 1) ω, ω (n + 1))) :=
        ih'.prodMk hEvalMeas
      change Measurable[ℱ (n + 1)] (fun ω : Trajectory d L ↦ process x0 (n + 1 + 1) ω)
      rw [show (fun ω ↦ process x0 (n + 1 + 1) ω) =
        fun ω ↦ step (process x0 (n + 1) ω) (ω (n + 1)).1 (ω (n + 1)).2 from rfl]
      exact hStep.comp hPair

/-- The voter-model configuration process is adapted to the lagged
history filtration generated by the update choices seen so far. -/
theorem adapted_process {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    Adapted
      (Filtration.natural
        (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
        stronglyMeasurable_updateHistory)
      (process x0) := by
  intro n
  cases n with
  | zero =>
      change Measurable[(
        Filtration.natural
          (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
          stronglyMeasurable_updateHistory) 0]
        (fun _ : Trajectory d L ↦ x0)
      exact measurable_const
  | succ n =>
      rw [natural_updateHistory_succ]
      simpa using adapted_process_raw (x0 := x0) n

/-- The opinion-count process is strongly adapted to the lagged history
filtration. -/
theorem stronglyAdapted_opinionCountProcess {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    StronglyAdapted
      (Filtration.natural
        (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
        stronglyMeasurable_updateHistory)
      (opinionCountProcess x0) := by
  let ℱ : Filtration ℕ _ :=
    Filtration.natural
      (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
      stronglyMeasurable_updateHistory
  have hCount : Measurable (opinionCount : Config d L → ℝ) := Measurable.of_discrete
  -- Proof comment: the count process is the measurable image of the adapted configuration
  -- process under the finite-valued map `opinionCount`.
  exact Adapted.stronglyAdapted (hf := ((fun n ↦
    hCount.comp (adapted_process (x0 := x0) n)) :
      Adapted ℱ (opinionCountProcess x0)))

/-- Each time slice of the opinion-count process is integrable because
it is uniformly bounded by the finite number of voter sites. -/
theorem integrable_opinionCountProcess {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    ∀ n, Integrable (opinionCountProcess x0 n) (trajectoryMeasure d L) := by
  let ℱ : Filtration ℕ _ :=
    Filtration.natural
      (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
      stronglyMeasurable_updateHistory
  intro n
  have hMeas :
      AEStronglyMeasurable (opinionCountProcess x0 n) (trajectoryMeasure d L) :=
    ((stronglyAdapted_opinionCountProcess (x0 := x0) n).mono (ℱ.le n)).aestronglyMeasurable
  have hBound :
      ∀ᵐ ω ∂ trajectoryMeasure d L,
        ‖opinionCountProcess x0 n ω‖ ≤ Fintype.card (Site d L) := by
    filter_upwards [Filter.Eventually.of_forall fun ω ↦
      opinionCount_nonneg_le_card (process x0 n ω)] with ω hω
    have hnonneg :
        0 ≤ opinionCount (process x0 n ω) := by
      simpa [opinionCountProcess] using hω.1
    change ‖opinionCount (process x0 n ω)‖ ≤ Fintype.card (Site d L)
    simpa [Real.norm_of_nonneg hnonneg] using hω.2
  -- Proof comment: the finite site count provides an `L¹`-dominating constant.
  exact Integrable.mono' (integrable_const (Fintype.card (Site d L) : ℝ)) hMeas hBound

/-- The next opinion count is a finite sum over the unique fresh update
choice selected at time `n`. -/
private theorem opinionCountProcess_succ_eq_sum {d : ℕ+} {L : ℕ+}
    (x0 : Config d L) (n : ℕ) :
    opinionCountProcess x0 (n + 1) =
      fun ω ↦
        ∑ c : UpdateChoice d L,
          (if ω n = c then (1 : ℝ) else 0) *
            opinionCount (step (process x0 n ω) c.1 c.2) := by
  classical
  funext ω
  -- Proof comment: exactly one update choice contributes, namely the realized fresh choice `ω n`.
  symm
  rw [Finset.sum_eq_single (ω n)]
  · simp [opinionCountProcess, process_succ]
  · intro c _ hc
    simp [hc, eq_comm]
  · simp

/-- Conditioning the next opinion count on the lagged history
filtration returns the current count. -/
theorem condExp_opinionCountProcess_succ {d : ℕ+} {L : ℕ+}
    (x0 : Config d L) :
    ∀ n,
      (trajectoryMeasure d L)[opinionCountProcess x0 (n + 1) |
        Filtration.natural
          (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
          stronglyMeasurable_updateHistory n]
        =ᵐ[trajectoryMeasure d L] opinionCountProcess x0 n := by
  let ℱ : Filtration ℕ _ :=
    Filtration.natural
      (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
      stronglyMeasurable_updateHistory
  intro n
  classical
  let coeff : UpdateChoice d L → Trajectory d L → ℝ := fun c ω ↦
    opinionCount (step (process x0 n ω) c.1 c.2)
  let ind : UpdateChoice d L → Trajectory d L → ℝ := fun c ω ↦
    if ω n = c then (1 : ℝ) else 0
  have hIndEq : ∀ c,
      ind c = {ω : Trajectory d L | ω n = c}.indicator (fun _ ↦ (1 : ℝ)) := by
    intro c
    funext ω
    by_cases hω : ω n = c <;> simp [ind, hω]
  have hCoeffStrong : ∀ c, StronglyMeasurable[ℱ n] (coeff c) := by
    intro c
    have hCoeffMeas :
        Measurable[ℱ n] (coeff c) :=
      (Measurable.of_discrete :
        Measurable (fun x : Config d L ↦ opinionCount (step x c.1 c.2))).comp
        (adapted_process (x0 := x0) n)
    -- Proof comment: fixing the fresh update choice turns the coefficient into a measurable
    -- function of the current configuration alone.
    exact hCoeffMeas.stronglyMeasurable
  have hCoeffIntegrable : ∀ c, Integrable (coeff c) (trajectoryMeasure d L) := by
    intro c
    have hMeas :
        AEStronglyMeasurable (coeff c) (trajectoryMeasure d L) :=
      ((hCoeffStrong c).mono (ℱ.le n)).aestronglyMeasurable
    have hBound :
        ∀ᵐ ω ∂ trajectoryMeasure d L,
          ‖coeff c ω‖ ≤ Fintype.card (Site d L) := by
      filter_upwards [Filter.Eventually.of_forall fun ω ↦
        opinionCount_nonneg_le_card
          (step (process x0 n ω) c.1 c.2)] with ω hω
      have hnonneg : 0 ≤ coeff c ω := by
        simpa [coeff] using hω.1
      simpa [coeff, Real.norm_of_nonneg hnonneg] using hω.2
    exact Integrable.mono' (integrable_const (Fintype.card (Site d L) : ℝ)) hMeas hBound
  have hIndIntegrable : ∀ c, Integrable (ind c) (trajectoryMeasure d L) := by
    intro c
    rw [hIndEq c]
    exact ((integrable_const (1 : ℝ) : Integrable (fun _ : Trajectory d L ↦ (1 : ℝ))
      (trajectoryMeasure d L)).indicator (measurableSet_updateChoice c n))
  have hProdEqIndicator : ∀ c,
      (fun ω ↦ ind c ω * coeff c ω) =
        {ω : Trajectory d L | ω n = c}.indicator (coeff c) := by
    intro c
    funext ω
    rw [hIndEq c]
    by_cases hω : ω n = c <;> simp [coeff, hω]
  have hSumRep :
      opinionCountProcess x0 (n + 1) =
        ∑ c : UpdateChoice d L, fun ω ↦ ind c ω * coeff c ω := by
    funext ω
    simp [ind, coeff, opinionCountProcess_succ_eq_sum]
  have hProdIntegrable : ∀ c,
      Integrable (fun ω ↦ ind c ω * coeff c ω) (trajectoryMeasure d L) := by
    intro c
    rw [hProdEqIndicator c]
    exact (hCoeffIntegrable c).indicator (measurableSet_updateChoice c n)
  calc
    (trajectoryMeasure d L)[opinionCountProcess x0 (n + 1) | ℱ n]
        =ᵐ[trajectoryMeasure d L]
          (trajectoryMeasure d L)[∑ c : UpdateChoice d L,
            fun ω ↦ ind c ω * coeff c ω | ℱ n] := by
          refine condExp_congr_ae ?_
          exact Filter.EventuallyEq.of_eq hSumRep
    _ =ᵐ[trajectoryMeasure d L]
          ∑ c : UpdateChoice d L,
            (trajectoryMeasure d L)[fun ω ↦ ind c ω * coeff c ω | ℱ n] := by
          simpa using
            (condExp_finsetSum
              (s := Finset.univ)
              (f := fun c ω ↦ ind c ω * coeff c ω)
              (fun c _ ↦ hProdIntegrable c) (ℱ n))
    _ =ᵐ[trajectoryMeasure d L]
          ∑ c : UpdateChoice d L,
            fun ω ↦ ((trajectoryMeasure d L)[ind c | ℱ n] ω) * coeff c ω := by
          exact eventuallyEq_sum fun c _ =>
            condExp_mul_of_stronglyMeasurable_right
              (hCoeffStrong c) (hProdIntegrable c) (hIndIntegrable c)
    _ =ᵐ[trajectoryMeasure d L]
          ∑ c : UpdateChoice d L,
            fun ω ↦ updateChoiceMassReal d L * coeff c ω := by
          exact eventuallyEq_sum fun c _ =>
            (condExp_updateChoiceIndicator (n := n) c).mul
              Filter.EventuallyEq.rfl
    _ =ᵐ[trajectoryMeasure d L]
          fun ω ↦
            updateChoiceMassReal d L *
              ∑ c : UpdateChoice d L, coeff c ω := by
          refine Filter.EventuallyEq.of_eq ?_
          funext ω
          simp [Finset.mul_sum]
    _ =ᵐ[trajectoryMeasure d L] opinionCountProcess x0 n := by
          have hCardNe :
              (Fintype.card (UpdateChoice d L) : ℝ) ≠ 0 := by
            exact_mod_cast (Fintype.card_ne_zero : Fintype.card (UpdateChoice d L) ≠ 0)
          have hMass :
              updateChoiceMassReal d L =
                (Fintype.card (UpdateChoice d L) : ℝ)⁻¹ := by
            simp [updateChoiceMassReal, updateChoiceMass]
          refine Filter.EventuallyEq.of_eq ?_
          funext ω
          calc
            updateChoiceMassReal d L *
                ∑ c : UpdateChoice d L, coeff c ω
                =
                  (Fintype.card (UpdateChoice d L) : ℝ)⁻¹ *
                    ((Fintype.card (UpdateChoice d L) : ℝ) *
                      opinionCount (process x0 n ω)) := by
                      simp [coeff, hMass, sum_opinionCount_step]
            _ = opinionCount (process x0 n ω) := by
                  field_simp [hCardNe]
            _ = opinionCountProcess x0 n ω := by rfl

-- Proof sketch: condition on the past update choices up to time `n - 1`, i.e. on
-- `σ((I_k, N_k) : k < n)`. The next update `(I_n, N_n)` is then independent of that past; exactly
-- one site changes, and the uniform choice of the updated site and neighbor keeps the conditional
-- expectation of the total number of `1`-opinions equal to its current value.
/-- Under the uniform driving law, the total number of opinion-`1` voters is a martingale
for the natural filtration of the lagged update history. -/
theorem martingale_opinionCountProcess {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    Martingale (opinionCountProcess x0)
      (Filtration.natural
        (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
        stronglyMeasurable_updateHistory)
      (trajectoryMeasure d L) := by
  -- Route correction: reduce the martingale proof to a one-step kernel average instead of
  -- unfolding conditional expectation directly in the main theorem.
  refine martingale_nat (stronglyAdapted_opinionCountProcess (x0 := x0))
    (integrable_opinionCountProcess (x0 := x0)) ?_
  intro n
  -- Proof comment: the dedicated one-step conditional-expectation helper is exactly the
  -- martingale recursion required by `martingale_nat`.
  simpa using (condExp_opinionCountProcess_succ (x0 := x0) n).symm

/-- The real-valued opinion count is always the cast of a natural
number. -/
theorem opinionCount_natValued {d : ℕ+} {L : ℕ+} (x : Config d L) :
    ∃ k : ℕ, opinionCount x = (k : ℝ) := by
  classical
  -- Proof comment: rewrite the Boolean sum in `ℕ` and then cast it to `ℝ`.
  refine ⟨∑ i : Site d L, if x i then (1 : ℕ) else 0, ?_⟩
  simp [opinionCount]

/-- If every voter-model update fixes a configuration, then the
configuration is unanimous. -/
theorem exists_updateChoice_step_ne_of_not_unanimous {d : ℕ+} {L : ℕ+} (x : Config d L)
    (hx : ¬ ∃ b : Bool, x = unanimous d L b) :
    ∃ c : UpdateChoice d L, step x c.1 c.2 ≠ x := by
  classical
  by_contra hNoChange
  have hFixed : ∀ i : Site d L, ∀ u : Direction d, step x i u = x := by
    intro i u
    by_contra hStep
    exact hNoChange ⟨(i, u), hStep⟩
  have hNeighbor :
      ∀ i : Site d L, ∀ u : Direction d, x (neighbor i u) = x i := by
    intro i u
    have hStep := hFixed i u
    simpa [step] using congrArg (fun y : Config d L ↦ y i) hStep
  have hShift :
      ∀ (i : Site d L) (k : Fin d) (m : ℕ),
        x (Function.update i k (i k + m)) = x i := by
    intro i k m
    induction m with
    | zero =>
        simp
    | succ m ihm =>
        let i' : Site d L := Function.update i k (i k + m)
        have hStep : x (neighbor i' (k, true)) = x i' := hNeighbor i' (k, true)
        have hCastUpdate :
            Function.update i k (i k + ((m + 1 : ℕ) : ZMod L)) =
              Function.update i k (i k + (m : ℕ) + 1) := by
          ext j
          by_cases hj : j = k
          · subst hj
            simp [Nat.cast_add, add_assoc]
          · simp [hj]
        have hNeighborForm :
            neighbor i' (k, true) = Function.update i k (i k + m + 1) := by
          ext j
          by_cases hj : j = k
          · subst hj
            simp [neighbor, i', add_assoc]
          · simp [neighbor, i', hj]
        -- Proof comment: repeated positive neighbor moves along a fixed coordinate preserve the
        -- opinion if every one-step update is trivial.
        calc
          x (Function.update i k (i k + ((m + 1 : ℕ) : ZMod L))) =
              x (Function.update i k (i k + (m : ℕ) + 1)) := by
            rw [hCastUpdate]
          _ = x (neighbor i' (k, true)) := by
            rw [hNeighborForm]
          _ = x i' := hStep
          _ = x i := ihm
  have hConstFromDefault :
      ∀ j : Site d L, x j = x (default : Site d L) := by
    intro j
    let partialSite : Finset (Fin d) → Site d L := fun s k ↦ if k ∈ s then j k else 0
    have hPartial :
        ∀ s : Finset (Fin d), x (partialSite s) = x (default : Site d L) := by
      intro s
      refine Finset.induction ?_ ?_ s
      · change x (fun _ ↦ (0 : ZMod L)) = x (default : Site d L)
        rfl
      · intro a s ha hs
        let i : Site d L := partialSite s
        have hAdvance := hShift i a (j a).val
        have hAdvanceForm :
            Function.update i a (i a + (j a).val) = partialSite (insert a s) := by
          ext k
          by_cases hk : k = a
          · subst hk
            simp [i, partialSite, ha, ZMod.natCast_val]
          · simp [i, partialSite, hk, ha]
        -- Proof comment: add one new coordinate of `j` at a time, using a positive torus step
        -- from the already constructed partial site.
        calc
          x (partialSite (insert a s)) = x (Function.update i a (i a + (j a).val)) := by
            rw [hAdvanceForm]
          _ = x i := hAdvance
          _ = x (default : Site d L) := hs
    simpa [partialSite] using hPartial Finset.univ
  have hUnanimous : ∃ b : Bool, x = unanimous d L b := by
    refine ⟨x (default : Site d L), ?_⟩
    ext j
    -- Proof comment: every site has the same opinion as the default torus site.
    simpa [unanimous] using hConstFromDefault j
  exact hx hUnanimous

/-- If along one trajectory the opinion count eventually stops changing
and every update choice reappears arbitrarily late, then the trajectory eventually reaches one of
the two unanimous configurations. -/
theorem eventuallyConsensus_of_eventuallyConst_and_recurrent
    {d : ℕ+} {L : ℕ+} (x0 : Config d L) (ω : Trajectory d L)
    (hCount :
      Filter.EventuallyConst (fun n ↦ opinionCountProcess x0 n ω) Filter.atTop)
    (hRecurrent :
      ∀ c : UpdateChoice d L, ∀ N : ℕ, ∃ n ≥ N, ω n = c) :
    ω ∈ eventuallyConsensus x0 := by
  rw [Filter.eventuallyConst_atTop] at hCount
  rcases hCount with ⟨n0, hCount⟩
  let xTail := process x0 n0 ω
  have hFrozenStep :
      ∀ n ≥ n0, process x0 (n + 1) ω = process x0 n ω := by
    intro n hn
    have hEqCount :
        opinionCountProcess x0 (n + 1) ω = opinionCountProcess x0 n ω := by
      calc
        opinionCountProcess x0 (n + 1) ω = opinionCountProcess x0 n0 ω := by
          exact hCount (n + 1) (le_trans hn (Nat.le_succ n))
        _ = opinionCountProcess x0 n ω := (hCount n hn).symm
    have hStepSelf :=
      (step_eq_self_iff_opinionCount_eq
        (x := process x0 n ω) (i := (ω n).1) (u := (ω n).2)).2
        (by simpa [opinionCountProcess, process_zero, process_succ] using hEqCount)
    -- Proof comment: a frozen count forces the realized update to be the identity step.
    simpa [process_zero, process_succ] using hStepSelf
  have hTailConst :
      ∀ n ≥ n0, process x0 n ω = xTail := by
    intro n hn
    have hShifted :
        process x0 (n0 + (n - n0)) ω = xTail := by
      induction (n - n0) with
      | zero =>
          simp [xTail]
      | succ k ih =>
          have hStep :
              process x0 (n0 + k + 1) ω = process x0 (n0 + k) ω := by
            simpa [Nat.add_assoc] using hFrozenStep (n0 + k) (Nat.le_add_right n0 k)
          calc
            process x0 (n0 + (k + 1)) ω = process x0 (n0 + k + 1) ω := by
              simp [Nat.add_assoc]
            _ = process x0 (n0 + k) ω := hStep
            _ = xTail := ih
    simpa [Nat.add_sub_of_le hn] using hShifted
  have hTailUnanimous : ∃ b : Bool, xTail = unanimous d L b := by
    by_contra hxTail
    obtain ⟨c, hc⟩ := exists_updateChoice_step_ne_of_not_unanimous xTail hxTail
    obtain ⟨n, hn, hωn⟩ := hRecurrent c n0
    have hAtN : process x0 n ω = xTail := hTailConst n hn
    have hAtSucc : process x0 (n + 1) ω = xTail :=
      hTailConst (n + 1) (le_trans hn (Nat.le_succ n))
    have hChanged :
        process x0 (n + 1) ω = step xTail c.1 c.2 := by
      -- Proof comment: at time `n`, the process is already frozen at `xTail`, and the realized
      -- update choice is exactly `c`.
      calc
        process x0 (n + 1) ω
            = step (process x0 n ω) (ω n).1 (ω n).2 := by
              exact process_succ x0 n ω
        _ = step xTail c.1 c.2 := by simp [hAtN, hωn]
    exact hc (hChanged.symm.trans hAtSucc)
  rcases hTailUnanimous with ⟨b, hb⟩
  refine ⟨b, n0, ?_⟩
  intro n hn
  -- Proof comment: once the tail state is unanimous, the whole trajectory stays in that
  -- unanimous configuration.
  simpa [hb] using hTailConst n hn

/-- The eventual absorption event in the unanimous opinion `b`
configuration is measurable. -/
theorem measurableSet_eventuallyConstantOpinion {d : ℕ+} {L : ℕ+} (x0 : Config d L)
    (b : Bool) :
    MeasurableSet (eventuallyConstantOpinion x0 b) := by
  let ℱ : Filtration ℕ _ :=
    Filtration.natural
      (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
      stronglyMeasurable_updateHistory
  have hEq :
      eventuallyConstantOpinion x0 b =
        ⋃ n0 : ℕ, ⋂ k : ℕ,
          {ω : Trajectory d L |
            process x0 (n0 + k) ω = unanimous d L b} := by
    ext ω
    constructor
    · rintro ⟨n0, hn0⟩
      refine Set.mem_iUnion.2 ⟨n0, ?_⟩
      refine Set.mem_iInter.2 ?_
      intro k
      simpa using hn0 (n0 + k) (Nat.le_add_right n0 k)
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n0, hω⟩
      refine ⟨n0, ?_⟩
      intro n hn
      have hTail :
          process x0 (n0 + (n - n0)) ω = unanimous d L b :=
        Set.mem_iInter.1 hω (n - n0)
      simpa [Nat.add_sub_of_le hn] using hTail
  rw [hEq]
  refine MeasurableSet.iUnion ?_
  intro n0
  refine MeasurableSet.iInter ?_
  intro k
  have hProc : Measurable (process x0 (n0 + k)) :=
    Adapted.measurable (hf := adapted_process (x0 := x0)) (i := n0 + k)
  -- Proof comment: the absorption event is a countable union of countable intersections of
  -- measurable equality cylinders for the finite-valued configuration process.
  simpa [Set.preimage] using
    hProc (measurableSet_singleton (unanimous d L b))

-- Proof sketch: the opinion-count martingale is bounded by the finite number of sites, hence it
-- converges almost surely. Since it takes integer values, it can change only finitely many times
-- almost surely; any nonconstant configuration has a uniform positive probability to change at the
-- next step, so only the two unanimous configurations can be absorbing.
/-- The finite voter model reaches one of the two unanimous configurations almost surely. -/
theorem ae_eventuallyConsensus {d : ℕ+} {L : ℕ+} (x0 : Config d L) :
    ∀ᵐ ω ∂ trajectoryMeasure d L, ω ∈ eventuallyConsensus x0 := by
  -- Route correction: combine bounded martingale convergence for the opinion count with the
  -- exclusion of every non-unanimous frozen configuration.
  let μ : Measure (Trajectory d L) := trajectoryMeasure d L
  let ℱ : Filtration ℕ _ :=
    Filtration.natural
      (updateHistory : ℕ → Trajectory d L → UpdateChoice d L)
      stronglyMeasurable_updateHistory
  have hBound :
      ∀ n, eLpNorm (opinionCountProcess x0 n) 1 μ ≤ Fintype.card (Site d L) := by
    intro n
    refine (eLpNorm_le_of_ae_bound (μ := μ) (p := 1)
      (C := Fintype.card (Site d L))
      (integrable_opinionCountProcess x0 n).aestronglyMeasurable ?_).trans ?_
    · filter_upwards [Filter.Eventually.of_forall fun ω ↦
        opinionCount_nonneg_le_card (process x0 n ω)] with ω hω
      have hnonneg :
          0 ≤ opinionCount (process x0 n ω) := by
        simpa [opinionCountProcess] using hω.1
      change ‖opinionCount (process x0 n ω)‖ ≤ Fintype.card (Site d L)
      simpa [Real.norm_of_nonneg hnonneg] using hω.2
    · simp [μ, measure_univ, ENNReal.ofReal_natCast]
  have hEventuallyConstCount :
      ∀ᵐ ω ∂ μ,
        Filter.EventuallyConst (fun n ↦ opinionCountProcess x0 n ω) Filter.atTop := by
    filter_upwards
      [(martingale_opinionCountProcess x0).submartingale.ae_tendsto_limitProcess hBound] with
      ω hω
    exact Filter.eventuallyConst_of_tendsto_natCast
      (fun n ↦ by
        obtain ⟨k, hk⟩ := opinionCount_natValued (process x0 n ω)
        exact ⟨k, by simpa [opinionCountProcess] using hk⟩)
      hω
  have hRecurrentChoices :
      ∀ᵐ ω ∂ μ, ∀ c : UpdateChoice d L, ∀ N : ℕ, ∃ n ≥ N, ω n = c := by
    rw [Filter.eventually_all]
    intro c
    filter_upwards [ae_mem_limsup_updateChoice (c := c)] with ω hω
    -- Proof comment: membership in the limsup event means that the chosen update reappears after
    -- every time threshold.
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
    exact hω
  filter_upwards [hEventuallyConstCount, hRecurrentChoices] with ω hCount hRecurrent
  exact eventuallyConsensus_of_eventuallyConst_and_recurrent x0 ω hCount hRecurrent

/-- Almost surely, the opinion-count process converges to the indicator
of eventual `true` consensus multiplied by the number of voter sites. -/
theorem ae_tendsto_opinionCountProcess {d : ℕ+} {L : ℕ+}
    (x0 : Config d L) :
    ∀ᵐ ω ∂ trajectoryMeasure d L,
      Filter.Tendsto (fun n ↦ opinionCountProcess x0 n ω) Filter.atTop
        (𝓝 (Set.indicator (eventuallyConstantOpinion x0 true)
          (fun _ ↦ (Fintype.card (Site d L) : ℝ)) ω)) := by
  filter_upwards [ae_eventuallyConsensus (x0 := x0)] with ω hConsensus
  rcases hConsensus with ⟨q, n0, hq⟩
  have hEventually :
      ∀ n ≥ n0,
        opinionCountProcess x0 n ω =
          Set.indicator (eventuallyConstantOpinion x0 true)
            (fun _ ↦ (Fintype.card (Site d L) : ℝ)) ω := by
    intro n hn
    have hState : process x0 n ω = unanimous d L q := hq n hn
    by_cases hqTrue : q = true
    · have hEventTrue : ω ∈ eventuallyConstantOpinion x0 true := by
        refine ⟨n0, ?_⟩
        intro m hm
        simpa [hqTrue] using hq m hm
      have hCount :
          opinionCountProcess x0 n ω = (Fintype.card (Site d L) : ℝ) := by
        simpa [opinionCountProcess, hState, hqTrue] using
          (opinionCount_unanimous (d := d) (L := L) true)
      -- Proof comment: on the `true`-consensus branch, the limiting count is the full site
      -- cardinality and therefore matches the indicator-scaled target.
      simpa [Set.indicator_of_mem hEventTrue] using hCount
    · have hqFalse : q = false := by
        cases q <;> simp at hqTrue ⊢
      have hEventFalse : ω ∈ eventuallyConstantOpinion x0 false := by
        refine ⟨n0, ?_⟩
        intro m hm
        simpa [hqFalse] using hq m hm
      have hNotEventTrue : ω ∉ eventuallyConstantOpinion x0 true := by
        intro hEventTrue
        exact Set.disjoint_left.mp (disjoint_eventuallyConstantOpinion (x0 := x0))
          hEventFalse hEventTrue
      have hCount :
          opinionCountProcess x0 n ω = 0 := by
        simpa [opinionCountProcess, hState, hqFalse] using
          (opinionCount_unanimous (d := d) (L := L) false)
      -- Proof comment: on the `false`-consensus branch, the indicator vanishes and the count is
      -- eventually `0`.
      simpa [Set.indicator_of_notMem hNotEventTrue] using hCount
  -- Proof comment: after the almost-sure consensus time, the count process is literally constant
  -- with the indicator-scaled value.
  exact tendsto_atTop_of_eventually_const hEventually

/-- The indicator of eventual `true` consensus, scaled by the number
of sites, has expectation equal to the initial number of opinion-`1` voters. -/
private theorem integral_trueConsensusIndicator {d : ℕ+} {L : ℕ+}
    (x0 : Config d L) :
    ∫ ω, Set.indicator (eventuallyConstantOpinion x0 true)
      (fun _ ↦ (Fintype.card (Site d L) : ℝ)) ω ∂ trajectoryMeasure d L =
      opinionCount x0 := by
  let μ : Measure (Trajectory d L) := trajectoryMeasure d L
  let siteCard : ℝ := Fintype.card (Site d L)
  have hBound :
      ∀ n, ∀ᵐ ω ∂ μ, ‖opinionCountProcess x0 n ω‖ ≤ siteCard := by
    intro n
    filter_upwards [Filter.Eventually.of_forall fun ω ↦
      opinionCount_nonneg_le_card (process x0 n ω)] with ω hω
    have hnonneg :
        0 ≤ opinionCount (process x0 n ω) := by
      simpa [opinionCountProcess] using hω.1
    change ‖opinionCount (process x0 n ω)‖ ≤ siteCard
    simpa [siteCard, Real.norm_of_nonneg hnonneg] using hω.2
  have hIntegralTendsto :
      Filter.Tendsto (fun n ↦ ∫ ω, opinionCountProcess x0 n ω ∂μ) Filter.atTop
        (𝓝 (∫ ω,
          Set.indicator (eventuallyConstantOpinion x0 true) (fun _ ↦ siteCard) ω ∂μ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (bound := fun _ ↦ siteCard)
      ?_ (integrable_const siteCard) hBound ?_
    · intro n
      exact (integrable_opinionCountProcess (x0 := x0) n).aestronglyMeasurable
    · simpa [μ, siteCard] using
        ae_tendsto_opinionCountProcess (x0 := x0)
  have hExpectationConst :
      ∀ n, ∫ ω, opinionCountProcess x0 n ω ∂μ = opinionCount x0 := by
    intro n
    calc
      ∫ ω, opinionCountProcess x0 n ω ∂μ
          = ∫ ω, opinionCountProcess x0 0 ω ∂μ := by
              exact
                (martingale_expectation_eq (martingale_opinionCountProcess x0)
                  (Nat.zero_le n)).symm
      _ = opinionCount x0 := by
            simp [opinionCountProcess]
  have hConstIntegral :
      Filter.Tendsto (fun n ↦ ∫ ω, opinionCountProcess x0 n ω ∂μ) Filter.atTop
        (𝓝 (opinionCount x0)) := by
    have hConst :
        (fun n ↦ ∫ ω, opinionCountProcess x0 n ω ∂μ) =
          fun _ : ℕ ↦ opinionCount x0 := by
      funext n
      exact hExpectationConst n
    rw [hConst]
    exact tendsto_const_nhds
  -- Proof comment: dominated convergence identifies the limit integral with the constant
  -- martingale expectation.
  exact tendsto_nhds_unique hIntegralTendsto hConstIntegral

/-- The probability of eventual absorption in the unanimous `true`
configuration equals the initial frequency of opinion `1`. -/
theorem probability_eventuallyConstantOpinion_true {d : ℕ+} {L : ℕ+}
    (x0 : Config d L) :
    (trajectoryMeasure d L (eventuallyConstantOpinion x0 true)).toReal =
      opinionCount x0 / Fintype.card (Site d L) := by
  let μ : Measure (Trajectory d L) := trajectoryMeasure d L
  let siteCard : ℝ := Fintype.card (Site d L)
  have hMeasTrue : MeasurableSet (eventuallyConstantOpinion x0 true) :=
    measurableSet_eventuallyConstantOpinion (x0 := x0) true
  have hIntegralEq :
      ∫ ω, Set.indicator (eventuallyConstantOpinion x0 true) (fun _ ↦ siteCard) ω ∂μ =
        opinionCount x0 := by
    simpa [μ, siteCard] using integral_trueConsensusIndicator (x0 := x0)
  have hIndicatorIntegral :
      ∫ ω, Set.indicator (eventuallyConstantOpinion x0 true) (fun _ ↦ siteCard) ω ∂μ =
        μ.real (eventuallyConstantOpinion x0 true) * siteCard := by
    simpa [smul_eq_mul] using
      (MeasureTheory.integral_indicator_const (μ := μ) siteCard hMeasTrue)
  have hCardNe : siteCard ≠ 0 := by
    have hCardPos : 0 < siteCard := by
      simp [siteCard]
    exact ne_of_gt hCardPos
  have hProbabilityReal :
      μ.real (eventuallyConstantOpinion x0 true) = opinionCount x0 / siteCard := by
    apply (eq_div_iff hCardNe).2
    rw [← hIndicatorIntegral]
    exact hIntegralEq
  -- Proof comment: rewrite the indicator integral as the measure of the measurable event times
  -- the constant site cardinality, then divide by that nonzero cardinality.
  simpa [Measure.real, μ, siteCard] using hProbabilityReal

/-- The probability of eventual absorption in the unanimous `false`
configuration equals the initial frequency of opinion `0`. -/
theorem probability_eventuallyConstantOpinion_false {d : ℕ+} {L : ℕ+}
    (x0 : Config d L) :
    (trajectoryMeasure d L (eventuallyConstantOpinion x0 false)).toReal =
      1 - opinionCount x0 / Fintype.card (Site d L) := by
  let μ : Measure (Trajectory d L) := trajectoryMeasure d L
  have hMeasTrue : MeasurableSet (eventuallyConstantOpinion x0 true) :=
    measurableSet_eventuallyConstantOpinion (x0 := x0) true
  have hMeasFalse : MeasurableSet (eventuallyConstantOpinion x0 false) :=
    measurableSet_eventuallyConstantOpinion (x0 := x0) false
  have hTrueProbability :
      μ.real (eventuallyConstantOpinion x0 true) =
        opinionCount x0 / Fintype.card (Site d L) := by
    simpa [Measure.real, μ] using probability_eventuallyConstantOpinion_true (x0 := x0)
  have hConsensusMeas : MeasurableSet (eventuallyConsensus x0) := by
    rw [eventuallyConsensus_eq_union]
    exact hMeasFalse.union hMeasTrue
  have hConsensusProbability : μ.real (eventuallyConsensus x0) = 1 := by
    have hAeConsensus : eventuallyConsensus x0 ∈ ae μ :=
      ae_eventuallyConsensus x0
    have hProbConsensus : μ (eventuallyConsensus x0) = 1 :=
      (MeasureTheory.mem_ae_iff_prob_eq_one hConsensusMeas).1 hAeConsensus
    simp [Measure.real, hProbConsensus]
  have hConsensusDecomp :
      μ.real (eventuallyConsensus x0) =
        μ.real (eventuallyConstantOpinion x0 false) +
          μ.real (eventuallyConstantOpinion x0 true) := by
    rw [eventuallyConsensus_eq_union]
    exact MeasureTheory.measureReal_union
      (disjoint_eventuallyConstantOpinion (x0 := x0)) hMeasTrue
  have hFalseProbability :
      μ.real (eventuallyConstantOpinion x0 false) =
        1 - opinionCount x0 / Fintype.card (Site d L) := by
    rw [hConsensusDecomp, hTrueProbability] at hConsensusProbability
    linarith
  -- Proof comment: the `false`-consensus event is the disjoint complement of the `true`-consensus
  -- event inside the almost-sure consensus event.
  simpa [Measure.real, μ] using hFalseProbability

/-- The eventual-absorption probability for a prescribed consensus
opinion `b`. -/
theorem probability_eventuallyConstantOpinion {d : ℕ+} {L : ℕ+} (x0 : Config d L)
    (b : Bool) :
    (trajectoryMeasure d L (eventuallyConstantOpinion x0 b)).toReal =
      if b then opinionCount x0 / Fintype.card (Site d L)
      else 1 - opinionCount x0 / Fintype.card (Site d L) := by
  -- Route correction: dispatch to the dedicated one-sided probability theorems instead of
  -- rebuilding the full stochastic endgame inside this Boolean-valued statement.
  cases b with
  | false =>
      simpa using probability_eventuallyConstantOpinion_false (x0 := x0)
  | true =>
      simpa using probability_eventuallyConstantOpinion_true (x0 := x0)

end ProbabilityTheory.VoterModel
