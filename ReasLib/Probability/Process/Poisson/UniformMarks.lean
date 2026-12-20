/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.UnitIntervalGrid
public import ReasLib.Probability.Distributions.Poisson.Splitting
public import ReasLib.Probability.Independence.IID
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Tactic.FinCases

/-!
# Poisson counts from uniform marks on the unit interval

Select a Poisson number of independent uniform marks on `[0, 1]`,
with the number independent of the sequence of marks. Counting the
selected marks in `(0, t]` gives a nondecreasing process starting at
zero. Its increments are independent, and the count on `(s, t]`
has Poisson parameter equal to the intensity times `t - s`.
The proof splits the selected marks among the cells of a finite time grid.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open MeasureTheory unitInterval
open scoped BigOperators NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

noncomputable section

/-- The counting process obtained from a Poisson number of marks on `[0,1]`, where `L` is the
random number of marks and `X n` is the location of the `n`th mark as an `I`-valued random
variable. The count at time `t` records how many of the first `L` marks fall in `(0,t]`. -/
@[expose] def poissonizedUniformCountingProcess (L : Ω → ℕ) (X : ℕ → Ω → I) :
    I → Ω → ℕ :=
  fun t ω ↦ Finset.sum (Finset.Icc 1 (L ω))
    (fun i ↦ if (0 : I) < X i ω ∧ X i ω ≤ t then 1 else 0)

/-- The Poissonized counting process counts the marks among `X 1, …, X (L ω)` that lie in
`(0,t]`. -/
theorem poissonizedUniformCountingProcess_apply (L : Ω → ℕ) (X : ℕ → Ω → I)
    (t : I) (ω : Ω) :
    poissonizedUniformCountingProcess L X t ω =
      Finset.sum (Finset.Icc 1 (L ω))
        (fun i ↦ if (0 : I) < X i ω ∧ X i ω ≤ t then 1 else 0) :=
  rfl

/-- Subtracting the indicators of `(0,t]` and `(0,s]` isolates the
intermediate cell `(s,t]`. -/
private theorem intervalIndicator_sub {x s t : I} (hst : s ≤ t) :
    (if (0 : I) < x ∧ x ≤ t then 1 else 0) - (if (0 : I) < x ∧ x ≤ s then 1 else 0) =
      (if s < x ∧ x ≤ t then 1 else 0) := by
  -- Split on whether the point lies in `(0,t]`; this reduces the claim to the two geometric cases.
  by_cases hit : (0 : I) < x ∧ x ≤ t
  · rcases hit with ⟨h0, hxt⟩
    by_cases hs : x ≤ s
    · have hs' : (0 : I) < x ∧ x ≤ s := ⟨h0, hs⟩
      have hnot : ¬(s < x ∧ x ≤ t) := by
        intro hsx
        exact not_lt_of_ge hs hsx.1
      simp [hxt, hs']
    · have hsx : s < x := lt_of_not_ge hs
      have hs' : ¬((0 : I) < x ∧ x ≤ s) := by
        intro h
        exact hs h.2
      have hx0 : x ≠ 0 := ne_of_gt h0
      simp [hxt, hs', hsx, hx0]
  · have hs' : ¬((0 : I) < x ∧ x ≤ s) := by
      intro hs
      exact hit ⟨hs.1, hs.2.trans hst⟩
    have hnot : ¬(s < x ∧ x ≤ t) := by
      intro hsx
      exact hit ⟨lt_of_le_of_lt (show (0 : I) ≤ s from bot_le) hsx.1, hsx.2⟩
    simp [hit, hs', hnot]

section

variable (L : Ω → ℕ) (X : ℕ → Ω → I)

/-- Each increment of the Poissonized counting process is the number of
marks among `X 1, …, X (L ω)` that fall in the half-open interval `(s,t]`. -/
theorem poissonizedUniformCountingProcess_increment_eq_interval_count {s t : I} (hst : s ≤ t)
    (ω : Ω) :
    poissonizedUniformCountingProcess L X t ω - poissonizedUniformCountingProcess L X s ω =
      Finset.sum (Finset.Icc 1 (L ω))
        (fun i ↦ if s < X i ω ∧ X i ω ≤ t then 1 else 0) := by
  rw [poissonizedUniformCountingProcess, poissonizedUniformCountingProcess]
  -- Rewrite the increment as a sum of termwise differences.
  calc
    (∑ i ∈ Finset.Icc 1 (L ω), if (0 : I) < X i ω ∧ X i ω ≤ t then 1 else 0) -
        (∑ i ∈ Finset.Icc 1 (L ω), if (0 : I) < X i ω ∧ X i ω ≤ s then 1 else 0) =
      ∑ i ∈ Finset.Icc 1 (L ω),
        ((if (0 : I) < X i ω ∧ X i ω ≤ t then 1 else 0) -
          (if (0 : I) < X i ω ∧ X i ω ≤ s then 1 else 0)) := by
        symm
        refine Finset.sum_tsub_distrib (Finset.Icc 1 (L ω)) ?_
        intro i hi
        by_cases hit : (0 : I) < X i ω ∧ X i ω ≤ t
        · rcases hit with ⟨h0, hxt⟩
          by_cases hs : X i ω ≤ s
          · simp [hxt, h0, hs]
          · simp [hxt, h0, hs]
        · have hs' : ¬((0 : I) < X i ω ∧ X i ω ≤ s) := by
            intro hs
            exact hit ⟨hs.1, hs.2.trans hst⟩
          simp [hit, hs']
    -- Collapse each summand to the indicator of the cell `(s,t]`.
    _ = ∑ i ∈ Finset.Icc 1 (L ω), if s < X i ω ∧ X i ω ≤ t then 1 else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      exact intervalIndicator_sub hst

/-- The Poissonized counting process starts at zero because `(0,0]` is
empty. -/
theorem poissonizedUniformCountingProcess_zero_eq :
    poissonizedUniformCountingProcess L X 0 = 0 := by
  ext ω
  rw [poissonizedUniformCountingProcess]
  -- Every summand vanishes because no point can satisfy `x ≤ 0` and `0 < x` simultaneously.
  refine Finset.sum_eq_zero ?_
  intro i hi
  by_cases h0 : (0 : I) < X i ω
  · have hx0 : X i ω ≠ 0 := ne_of_gt h0
    simp [h0, hx0]
  · simp [h0]

/-- The Poissonized counting process is nondecreasing in time, since
increasing the right endpoint can only add marked points to the half-open interval `(0,t]`. -/
theorem poissonizedUniformCountingProcess_mono :
    Monotone (poissonizedUniformCountingProcess L X) := by
  intro s t hst ω
  rw [poissonizedUniformCountingProcess, poissonizedUniformCountingProcess]
  refine Finset.sum_le_sum ?_
  intro i hi
  by_cases hs : (0 : I) < X i ω ∧ X i ω ≤ s
  · have ht : (0 : I) < X i ω ∧ X i ω ≤ t := ⟨hs.1, hs.2.trans hst⟩
    simp [hs, ht]
  · by_cases ht : (0 : I) < X i ω ∧ X i ω ≤ t
    · by_cases hxs : X i ω ≤ s
      · have hs' : (0 : I) < X i ω ∧ X i ω ≤ s := ⟨ht.1, hxs⟩
        exact (hs hs').elim
      · simp [ht, hxs]
    · simp [hs, ht]

end

variable [MeasurableSpace Ω] (P : Measure Ω) (α : NNReal) (L : Ω → ℕ) (X : ℕ → Ω → I)

/-- `fullGridCount u h1 L X ω i` counts how many of the first `L ω`
marks receive the full-grid label `i`. -/
@[expose] def fullGridCount {m : ℕ} (u : Fin (m + 1) → I)
    (h1 : u (Fin.last m) = 1) (L : Ω → ℕ) (X : ℕ → Ω → I) (ω : Ω) :
    Fin (m + 1) → ℕ :=
  poissonizedMultinomialCount L (fun j ω' ↦ fullGridLabel u h1 (X (j + 1) ω')) ω

/-- Composing the uniform marks with the measurable full-grid label map
gives the pushforward law of the label partition. -/
private theorem gridLabel_hasLaw {m n : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1)
    (hX_law : ∀ n, HasLaw (X (n + 1)) (volume : Measure I) P) :
    HasLaw
      (fun ω ↦ fullGridLabel u h1 (X (n + 1) ω))
      (fullGridLabelPMF u hu h0 h1).toMeasure P := by
  have h_label :
      HasLaw (fullGridLabel u h1) ((volume : Measure I).map (fullGridLabel u h1))
        (volume : Measure I) := by
    exact
      (show MeasurePreserving (fullGridLabel u h1) (volume : Measure I)
          ((volume : Measure I).map (fullGridLabel u h1)) from
        ⟨measurable_fullGridLabel u hu h0 h1, rfl⟩).hasLaw
  -- Proof comment: transport the uniform law of `X (n + 1)` through the full-grid label map.
  simpa [fullGridLabelPMF, Measure.toPMF_toMeasure] using h_label.fun_comp (hX_law n)

/-- Restricting a sequence of marks to a finite prefix and then applying
the full-grid label coordinatewise is measurable. -/
private theorem measurable_prefix_gridLabel {m n : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1) :
    Measurable (fun x : ℕ → I ↦ fun j : Fin n ↦ fullGridLabel u h1 (x j)) := by
  -- Proof comment: each coordinate is an evaluation map followed by the measurable label map.
  refine Measurable.of_eval ?_
  intro j
  exact (measurable_fullGridLabel u hu h0 h1).comp (measurable_pi_apply (j : ℕ))

/-- The labeled first `n` marks remain independent after composing the
uniform marks with the measurable full-grid label map and restricting to the prefix `Fin n`. -/
private theorem iIndepFun_prefix_gridLabel {m n : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1)
    (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P) :
    iIndepFun
      (fun j : Fin n ↦ fun ω ↦ fullGridLabel u h1 (X (j + 1) ω)) P := by
  have hlabel_indep :
      iIndepFun (fun k : ℕ ↦ fun ω ↦ fullGridLabel u h1 (X (k + 1) ω)) P := by
    -- Proof comment: postcompose each independent coordinate with the measurable label map.
    exact hX_indep.comp (fun _ ↦ fullGridLabel u h1)
      (fun _ ↦ measurable_fullGridLabel u hu h0 h1)
  -- Proof comment: the finite prefix is obtained by precomposing with `Fin.val`.
  simpa using hlabel_indep.precomp Fin.val_injective

/-- Independence of the sample length from the whole mark sequence implies independence
from the label histogram of any fixed finite prefix. -/
private theorem indep_length_gridLabel_prefixCount {m n : ℕ} (u : Fin (m + 1) → I)
    (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1)
    (hLX_indep : IndepFun L (fun ω ↦ fun n : ℕ ↦ X (n + 1) ω) P) :
    IndepFun L
      (fun ω ↦
        multinomialCount
          (fun j : Fin n ↦ fun ω' ↦ fullGridLabel u h1 (X (j + 1) ω')) ω) P := by
  let prefixTuple : (ℕ → I) → (Fin n → Fin (m + 1)) :=
    fun x j ↦ fullGridLabel u h1 (x j)
  let countMap : (Fin n → Fin (m + 1)) → (Fin (m + 1) → ℕ) :=
    fun y ↦ multinomialCount (fun j : Fin n ↦ fun y' : Fin n → Fin (m + 1) ↦ y' j) y
  have hprefix_meas : Measurable prefixTuple :=
    measurable_prefix_gridLabel u hu h0 h1
  have hcount_meas : Measurable countMap :=
    measurable_of_finite _
  -- Proof comment: compose the sequence-valued independent partner first with the finite prefix
  -- label tuple, then with the deterministic count map on that finite tuple.
  change IndepFun (id ∘ L)
    ((countMap ∘ prefixTuple) ∘ fun ω (n : ℕ) ↦ X (n + 1) ω) P
  exact hLX_indep.comp measurable_id (hcount_meas.comp hprefix_meas)

omit [MeasurableSpace Ω] in
/-- The entries of the random-length full-grid count vector sum to the
realized sample size `L ω`. -/
theorem sum_gridMarkCount {m : ℕ} (u : Fin (m + 1) → I)
    (h1 : u (Fin.last m) = 1) (ω : Ω) :
    ∑ i, fullGridCount u h1 L X ω i = L ω := by
  -- Proof comment: `fullGridCount` is defined by applying `multinomialCount` to the finite prefix
  -- of length `L ω`, so the total count is exactly that prefix length.
  exact sum_multinomialCount
      (fun j : Fin (L ω) ↦ fun ω' ↦ fullGridLabel u h1 (X (j + 1) ω')) ω

omit [MeasurableSpace Ω] in
/-- On the event `L ω = n`, the random-length full-grid count vector is
exactly the fixed-length label-count vector of the first `n` marks. -/
theorem fullGridCount_eq_multinomialCount_of_length_eq {m n : ℕ}
    (u : Fin (m + 1) → I) (h1 : u (Fin.last m) = 1) {ω : Ω}
    (hLn : L ω = n) :
    fullGridCount u h1 L X ω =
      multinomialCount
        (fun j : Fin n ↦ fun ω' ↦ fullGridLabel u h1 (X (j + 1) ω')) ω := by
  -- Proof comment: after replacing `L ω` by `n`, both sides are definitionally the same count.
  subst hLn
  simp [fullGridCount, poissonizedMultinomialCount]

omit [MeasurableSpace Ω] in
/-- The singleton event for the random-length full-grid count vector is
the intersection of the length event `L = ∑ i, k i` with the corresponding fixed-length sample
count event. -/
private theorem gridMarkCount_preimage_singleton {m : ℕ}
    (u : Fin (m + 1) → I) (h1 : u (Fin.last m) = 1) (k : Fin (m + 1) → ℕ) :
    fullGridCount u h1 L X ⁻¹' {k} =
      {ω | L ω = ∑ i, k i} ∩
        {ω |
          multinomialCount
            (fun j : Fin (∑ i, k i) ↦ fun ω' ↦ fullGridLabel u h1 (X (j + 1) ω')) ω = k} := by
  ext ω
  constructor
  · intro hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    constructor
    · -- Proof comment: summing the coordinates of the count vector forces the sample length.
      have hsum : ∑ i, fullGridCount u h1 L X ω i = ∑ i, k i := by
        exact congrArg (fun v : Fin (m + 1) → ℕ ↦ ∑ i, v i) hω
      simpa [sum_gridMarkCount L X u h1 ω] using hsum
    · -- Proof comment: once the length is fixed, the random-length count reduces to the fixed
      -- finite-sample count on the first `∑ i, k i` marks.
      have hLω : L ω = ∑ i, k i := by
        have hsum : ∑ i, fullGridCount u h1 L X ω i = ∑ i, k i := by
          exact congrArg (fun v : Fin (m + 1) → ℕ ↦ ∑ i, v i) hω
        simpa [sum_gridMarkCount L X u h1 ω] using hsum
      simp only [Set.mem_ofPred_eq]
      rw [← fullGridCount_eq_multinomialCount_of_length_eq L X u h1 hLω]
      exact hω
  · rintro ⟨hLω, hω⟩
    -- Proof comment: the fixed-length count identity rewrites the target event back to the
    -- random-length full-grid count event.
    simp only [Set.mem_ofPred_eq] at hLω hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [fullGridCount_eq_multinomialCount_of_length_eq L X u h1 hLω]
    exact hω

/-- For i.i.d. positive-indexed marks, the uniform law of the first mark transfers to every
positive index. -/
private theorem iid_uniform_marks_hasLaw
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_law : HasLaw (X 1) (volume : Measure I) P) :
    ∀ n, HasLaw (X (n + 1)) (volume : Measure I) P := by
  intro n
  simpa using (hX_iid.identDistrib 0 n).hasLaw hX1_law

/-- The full-grid count singleton event has multinomial-times-Poisson mass, with Poisson
length evaluated at the sum of the specified cell counts. -/
private theorem measure_gridMarkCount_eq {m : ℕ}
    (u : Fin (m + 1) → I) (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1)
    (hL : HasLaw L (poissonMeasure α) P)
    (hLX_indep : IndepFun L (fun ω ↦ fun n : ℕ ↦ X (n + 1) ω) P)
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_law : HasLaw (X 1) (volume : Measure I) P)
    (k : Fin (m + 1) → ℕ) :
    P (fullGridCount u h1 L X ⁻¹' {k}) =
      (poissonMeasure α) {∑ i, k i} *
        ((Nat.multinomial Finset.univ k : ENNReal) *
          ∏ i, (fullGridLabelPMF u hu h0 h1 i) ^ k i) := by
  let label := fullGridLabel u h1
  let Y : ℕ → Ω → Fin (m + 1) := fun j ω ↦ label (X (j + 1) ω)
  have hlabel : Measurable label := measurable_fullGridLabel u hu h0 h1
  have hLY : IndepFun L (fun ω j ↦ Y j ω) P :=
    hLX_indep.comp measurable_id (Measurable.of_eval fun j ↦
      hlabel.comp (measurable_pi_apply j))
  have hY : iIndepFun Y P := hX_iid.iIndepFun.comp (fun _ ↦ label) (fun _ ↦ hlabel)
  have hY_law : ∀ j, HasLaw (Y j) (fullGridLabelPMF u hu h0 h1).toMeasure P :=
    fun j ↦ gridLabel_hasLaw P X u hu h0 h1 (iid_uniform_marks_hasLaw P X hX_iid hX1_law)
  exact measure_poissonizedMultinomialCount_eq L Y _ hL hLY hY hY_law k

/-- The whole full-grid count vector has the product Poisson law with
each cell rate equal to `α` times the corresponding uniform label probability. -/
theorem fullGridCountHasLawPiPoisson {m : ℕ}
    (u : Fin (m + 1) → I) (hu : Monotone u) (h0 : u 0 = 0) (h1 : u (Fin.last m) = 1)
    (hL : HasLaw L (poissonMeasure α) P)
    (hLX_indep : IndepFun L (fun ω ↦ fun n : ℕ ↦ X (n + 1) ω) P)
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_law : HasLaw (X 1) (volume : Measure I) P) :
    HasLaw
      (fun ω ↦ fun i ↦ fullGridCount u h1 L X ω i)
      (Measure.pi (fun i ↦ poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal))) P := by
  let label := fullGridLabel u h1
  let Y : ℕ → Ω → Fin (m + 1) := fun j ω ↦ label (X (j + 1) ω)
  have hlabel : Measurable label := measurable_fullGridLabel u hu h0 h1
  have hLY : IndepFun L (fun ω j ↦ Y j ω) P :=
    hLX_indep.comp measurable_id (Measurable.of_eval fun j ↦
      hlabel.comp (measurable_pi_apply j))
  have hY : iIndepFun Y P := hX_iid.iIndepFun.comp (fun _ ↦ label) (fun _ ↦ hlabel)
  have hY_law : ∀ j, HasLaw (Y j) (fullGridLabelPMF u hu h0 h1).toMeasure P :=
    fun j ↦ gridLabel_hasLaw P X u hu h0 h1 (iid_uniform_marks_hasLaw P X hX_iid hX1_law)
  exact hasLaw_poissonizedMultinomialCount_pi_poisson L Y _ hL hLY hY hY_law

omit [MeasurableSpace Ω] in
/-- Each successor cell count in `fullGridCount` is exactly the
corresponding process increment. -/
theorem fullGridCountSuccEqIncrement {m : ℕ}
    (u : Fin (m + 1) → I) (hu : Monotone u) (h1 : u (Fin.last m) = 1) (i : Fin m) (ω : Ω) :
    fullGridCount u h1 L X ω i.succ =
      poissonizedUniformCountingProcess L X (u i.succ) ω -
        poissonizedUniformCountingProcess L X (u i.castSucc) ω := by
  have hIcc :
      Finset.Icc 1 (L ω) =
        (Finset.range (L ω)).map
          ⟨fun j : ℕ ↦ j + 1, by
            intro a b hab
            exact Nat.succ.inj hab⟩ := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range]
    change (1 ≤ n ∧ n ≤ L ω) ↔ ∃ j : ℕ, j < L ω ∧ j + 1 = n
    constructor
    · intro hn
      exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨j, hj, hjn⟩
      omega
  have hlabel :
      ∀ j : ℕ,
        fullGridLabel u h1 (X (j + 1) ω) = i.succ ↔
          u i.castSucc < X (j + 1) ω ∧ X (j + 1) ω ≤ u i.succ := by
    intro j
    change X (j + 1) ω ∈ fullGridLabel u h1 ⁻¹' {i.succ} ↔
      X (j + 1) ω ∈ Set.Ioc (u i.castSucc) (u i.succ)
    rw [gridLabel_preimage_succ u hu h1 i]
  calc
    fullGridCount u h1 L X ω i.succ
        = ∑ j ∈ Finset.range (L ω),
            if fullGridLabel u h1 (X (j + 1) ω) = i.succ then 1 else 0 := by
            rw [fullGridCount, poissonizedMultinomialCount, multinomialCount]
            have hmap :
                (Finset.univ.filter
                    (fun j : Fin (L ω) =>
                      fullGridLabel u h1 (X (j + 1) ω) = i.succ)).map Fin.valEmbedding
                  =
                  (Finset.range (L ω)).filter
                    (fun j : ℕ => fullGridLabel u h1 (X (j + 1) ω) = i.succ) := by
              ext j
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨a, ha, rfl⟩
                exact ⟨a.2, ha⟩
              · rintro ⟨hj, hjlabel⟩
                exact ⟨⟨j, hj⟩, hjlabel, rfl⟩
            calc
              (Finset.univ.filter
                  (fun j : Fin (L ω) =>
                    fullGridLabel u h1 (X (j + 1) ω) = i.succ)).card
                  =
                  ((Finset.univ.filter
                    (fun j : Fin (L ω) =>
                      fullGridLabel u h1 (X (j + 1) ω) = i.succ)).map
                        Fin.valEmbedding).card := by
                    rw [Finset.card_map]
              _ =
                  ((Finset.range (L ω)).filter
                    (fun j : ℕ => fullGridLabel u h1 (X (j + 1) ω) = i.succ)).card := by
                    rw [hmap]
              _ = ∑ j ∈ Finset.range (L ω),
                    if fullGridLabel u h1 (X (j + 1) ω) = i.succ then 1 else 0 := by
                    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ j ∈ Finset.range (L ω),
          if u i.castSucc < X (j + 1) ω ∧ X (j + 1) ω ≤ u i.succ then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            simp [hlabel j]
    _ = ∑ j ∈ Finset.Icc 1 (L ω),
          if u i.castSucc < X j ω ∧ X j ω ≤ u i.succ then 1 else 0 := by
            rw [hIcc, Finset.sum_map]
            refine Finset.sum_congr rfl ?_
            intro j hj
            rfl
    _ = poissonizedUniformCountingProcess L X (u i.succ) ω -
          poissonizedUniformCountingProcess L X (u i.castSucc) ω := by
            symm
            rw [poissonizedUniformCountingProcess_increment_eq_interval_count L X
              (hu (Fin.castSucc_le_succ i)) ω]

/-- Adjoining the endpoints `0` and `1` to a finite monotone grid in `I`
produces a longer monotone grid whose interior successor cells are the original increments. -/
private def endpointAugmentedGrid {n : ℕ} (t : Fin (n + 1) → I) : Fin (n + 3) → I :=
  Fin.snoc (Fin.cons 0 t) 1

/-- The endpoint-augmented grid starts at `0`. -/
private theorem endpointAugmentedGrid_zero {n : ℕ} (t : Fin (n + 1) → I) :
    endpointAugmentedGrid t 0 = 0 := by
  simp [endpointAugmentedGrid]

/-- The endpoint-augmented grid ends at `1`. -/
private theorem endpointAugmentedGrid_last {n : ℕ} (t : Fin (n + 1) → I) :
    endpointAugmentedGrid t (Fin.last (n + 2)) = 1 := by
  simp [endpointAugmentedGrid]

/-- The successor interior points of `endpointAugmentedGrid t` are the
successor points of the original grid. -/
private theorem endpointAugmentedGrid_succ_succ {n : ℕ} (t : Fin (n + 1) → I) (i : Fin n) :
    endpointAugmentedGrid t (i.castSucc.succ.succ) = t i.succ := by
  unfold endpointAugmentedGrid
  rw [Fin.succ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

/-- The predecessor interior points of `endpointAugmentedGrid t` are the
predecessor points of the original grid. -/
private theorem endpointAugmentedGrid_castSucc_succ {n : ℕ} (t : Fin (n + 1) → I) (i : Fin n) :
    endpointAugmentedGrid t (i.castSucc.castSucc.succ) = t i.castSucc := by
  unfold endpointAugmentedGrid
  rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

/-- Adjoining the endpoints preserves monotonicity of the grid. -/
private theorem endpointAugmentedGrid_mono {n : ℕ} (t : Fin (n + 1) → I) (ht : Monotone t) :
    Monotone (endpointAugmentedGrid t) := by
  refine (Fin.monotone_iff_le_succ (f := endpointAugmentedGrid t)).2 ?_
  intro i
  cases i using Fin.lastCases with
  | last =>
      simpa [endpointAugmentedGrid] using (show t (Fin.last n) ≤ 1 from le_top)
  | cast j =>
      cases j using Fin.cases with
      | zero =>
          simp [endpointAugmentedGrid]
      | succ j =>
          have hj : t j.castSucc ≤ t j.succ := ht (Fin.castSucc_le_succ j)
          have hleft :
              endpointAugmentedGrid t j.succ.castSucc.castSucc =
                endpointAugmentedGrid t j.castSucc.castSucc.succ := by
            have hidx : j.succ.castSucc.castSucc = j.castSucc.castSucc.succ := by
              ext
              simp
            exact congrArg (endpointAugmentedGrid t) hidx
          have hright :
              endpointAugmentedGrid t j.succ.castSucc.succ =
                endpointAugmentedGrid t j.castSucc.succ.succ := by
            have hidx : j.succ.castSucc.succ = j.castSucc.succ.succ := by
              ext
              simp
            exact congrArg (endpointAugmentedGrid t) hidx
          rw [hleft, hright, endpointAugmentedGrid_castSucc_succ, endpointAugmentedGrid_succ_succ]
          exact hj

/-- If `L` has Poisson law of rate `α` and is independent of the i.i.d. uniform marks
`X₁, X₂, …`, the number of the first `L` marks in `(0,t]` starts at zero, is nondecreasing,
and has independent increments. The increment over `(s,t]` has Poisson law with rate
`α` times the interval length. -/
theorem poissonizedUniformCountingProcess_spec
    (hL : HasLaw L (poissonMeasure α) P)
    (hLX_indep : IndepFun L (fun ω ↦ fun n : ℕ ↦ X (n + 1) ω) P)
    (hX_iid : IsIID (fun n ↦ X (n + 1)) P)
    (hX1_law : HasLaw (X 1) (volume : Measure I) P) :
    let N := poissonizedUniformCountingProcess L X
    N 0 = 0 ∧
      Monotone N ∧
      HasIndepIncrements N P ∧
      ∀ ⦃s t : I⦄, s ≤ t →
        HasLaw
          (fun ω ↦ N t ω - N s ω)
          (poissonMeasure (α * Real.toNNReal ((t : ℝ) - (s : ℝ)))) P := by
  dsimp
  refine ⟨poissonizedUniformCountingProcess_zero_eq L X,
    poissonizedUniformCountingProcess_mono L X, ?_, ?_⟩
  · intro n t ht
    let u : Fin (n + 3) → I := endpointAugmentedGrid t
    have hu : Monotone u := endpointAugmentedGrid_mono t ht
    have h0 : u 0 = 0 := endpointAugmentedGrid_zero t
    have h1 : u (Fin.last (n + 2)) = 1 := endpointAugmentedGrid_last t
    have hfullLaw :
        HasLaw
          (fun ω ↦ fun i ↦ fullGridCount u h1 L X ω i)
          (Measure.pi (fun i ↦ poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal))) P :=
      fullGridCountHasLawPiPoisson P α L X u hu h0 h1 hL hLX_indep hX_iid hX1_law
    have hfullIndep :
        iIndepFun (fun i : Fin (n + 3) ↦ fun ω ↦ fullGridCount u h1 L X ω i) P := by
      have hmeas :
          ∀ i : Fin (n + 3), AEMeasurable (fun ω ↦ fullGridCount u h1 L X ω i) P :=
        fun i ↦ (measurable_pi_apply i).aemeasurable.comp_aemeasurable hfullLaw.aemeasurable
      have hcoordLaw :
          ∀ i : Fin (n + 3),
            HasLaw
              (fun ω ↦ fullGridCount u h1 L X ω i)
              (poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal)) P := by
        intro i
        have hevalLaw :
            HasLaw
              (Function.eval i)
              (poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal))
              (Measure.pi
                (fun j ↦
                  poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 j).toNNReal))) := by
          exact (measurePreserving_eval
            (fun j ↦ poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 j).toNNReal)) i).hasLaw
        simpa [Function.comp] using hevalLaw.fun_comp hfullLaw
      have hcoord_fun :
          (fun i : Fin (n + 3) ↦ Measure.map (fun ω ↦ fullGridCount u h1 L X ω i) P) =
            fun i ↦ poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal) := by
        funext i
        exact (hcoordLaw i).map_eq
      refine (@iIndepFun_iff_map_fun_eq_pi_map _ _ _ _ _ _ _ _ hL.isProbabilityMeasure hmeas).2 ?_
      simpa [hcoord_fun] using hfullLaw.map_eq
    have hsel_inj :
        Function.Injective (fun i : Fin n ↦ ((i.succ.castSucc).succ : Fin (n + 3))) := by
      intro a b hab
      exact Fin.ext <| by simpa using congrArg Fin.val hab
    have hselected :
        iIndepFun
          (fun i : Fin n ↦ fun ω ↦ fullGridCount u h1 L X ω ((i.succ.castSucc).succ)) P :=
      hfullIndep.precomp hsel_inj
    have hEq :
        (fun i : Fin n ↦ fun ω ↦ fullGridCount u h1 L X ω ((i.succ.castSucc).succ)) =
          fun i ω ↦
            poissonizedUniformCountingProcess L X (t i.succ) ω -
              poissonizedUniformCountingProcess L X (t i.castSucc) ω := by
      funext i ω
      simpa [u, endpointAugmentedGrid_succ_succ, endpointAugmentedGrid_castSucc_succ] using
        fullGridCountSuccEqIncrement L X u hu h1 i.succ.castSucc ω
    refine hselected.congr ?_
    intro i
    exact Filter.EventuallyEq.of_eq (by simpa using congrArg (fun f ↦ f i) hEq)
  · intro s t hst
    let middleGrid : Fin 2 → I := Fin.cons s (fun _ ↦ t)
    let u : Fin 4 → I := endpointAugmentedGrid middleGrid
    have hu : Monotone u := endpointAugmentedGrid_mono middleGrid (by
      refine (Fin.monotone_iff_le_succ (f := middleGrid)).2 ?_
      intro i
      fin_cases i
      simpa [middleGrid] using hst)
    have h0 : u 0 = 0 := endpointAugmentedGrid_zero middleGrid
    have h1 : u (Fin.last 3) = 1 := endpointAugmentedGrid_last middleGrid
    let middle : Fin 3 := ⟨1, by decide⟩
    have hleft : u middle.castSucc = s := rfl
    have hright : u middle.succ = t := rfl
    have hfullLaw :
        HasLaw
          (fun ω ↦ fun i ↦ fullGridCount u h1 L X ω i)
          (Measure.pi (fun i ↦ poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal))) P :=
      fullGridCountHasLawPiPoisson P α L X u hu h0 h1 hL hLX_indep hX_iid hX1_law
    have hcoordLaw :
        HasLaw
          (fun ω ↦ fullGridCount u h1 L X ω middle.succ)
          (poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 middle.succ).toNNReal)) P := by
      have hevalLaw :
          HasLaw
            (Function.eval middle.succ)
            (poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 middle.succ).toNNReal))
            (Measure.pi
              (fun i ↦
                poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal))) := by
        exact (measurePreserving_eval
          (fun i ↦ poissonMeasure (α * (fullGridLabelPMF u hu h0 h1 i).toNNReal))
          middle.succ).hasLaw
      simpa [Function.comp] using hevalLaw.fun_comp hfullLaw
    have hEq :
        (fun ω ↦ fullGridCount u h1 L X ω middle.succ) =
          fun ω ↦ poissonizedUniformCountingProcess L X t ω -
            poissonizedUniformCountingProcess L X s ω := by
      funext ω
      simpa only [hleft, hright] using
        fullGridCountSuccEqIncrement L X u hu h1 middle ω
    have hrate :
        (fullGridLabelPMF u hu h0 h1 middle.succ).toNNReal =
          Real.toNNReal ((t : ℝ) - (s : ℝ)) := by
      simpa only [hleft, hright] using
        fullGridLabelRateSuccEqIntervalLength u hu h0 h1 middle
    simpa [hEq, hrate] using hcoordLaw.congr (Filter.EventuallyEq.of_eq hEq.symm)

end

end ProbabilityTheory
