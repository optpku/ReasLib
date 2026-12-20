/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.FinCases

/-!
# Predictable simple processes

A predictable step representation uses a finite deterministic time
partition starting at zero. On each interval `(tᵢ, tᵢ₊₁]` the process
has a bounded coefficient measurable with respect to the filtration
at `tᵢ`. The represented real processes form a vector subspace and
are strongly predictable. Truncation at a deterministic time preserves
the subspace by refining the partition at the cutoff.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace MeasureTheory

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- A finite predictable-step representation of a real-valued process on `Ω × [0, ∞)`. -/
structure PredictableStepRepresentation (ℱ : Filtration NNReal mΩ) where
  /-- The number of stochastic time intervals. -/
  n : ℕ
  /-- The time partition `0 = t₀ < t₁ < ⋯ < tₙ` indexed by `Fin (n + 1)`. -/
  times : Fin (n + 1) → NNReal
  /-- The coefficient functions `h₀, …, hₙ₋₁` used on the successive time intervals. -/
  coeff : Fin n → Ω → ℝ
  /-- The partition starts at time `0`. -/
  times_zero : times 0 = 0
  /-- The partition times are strictly increasing. -/
  times_strictMono : StrictMono times
  /-- Each coefficient is bounded. -/
  coeff_bounded : ∀ i, ∃ C : ℝ, ∀ ω, |coeff i ω| ≤ C
  /-- Each coefficient is measurable with respect to the previous filtration time. -/
  coeff_measurable : ∀ i, Measurable[ℱ (times i.castSucc)] (coeff i)

/-- The piecewise-constant process associated to a predictable-step representation. -/
noncomputable def PredictableStepRepresentation.toProcess {ℱ : Filtration NNReal mΩ}
    (data : PredictableStepRepresentation ℱ) : NNReal → Ω → ℝ :=
  fun t ω ↦
    ∑ i,
      data.coeff i ω *
        Set.indicator (Set.Ioc (data.times i.castSucc) (data.times i.succ))
          (fun _ : NNReal ↦ (1 : ℝ)) t

-- Proof sketch: unfold `PredictableStepRepresentation.toProcess`; the process is defined by this
-- finite sum of coefficient functions times interval indicators.
/-- The process attached to a predictable-step datum is exactly the advertised finite sum over the
partition intervals. -/
theorem PredictableStepRepresentation.toProcess_apply {ℱ : Filtration NNReal mΩ}
    (data : PredictableStepRepresentation ℱ) (t : NNReal) (ω : Ω) :
    data.toProcess t ω =
      ∑ i,
        data.coeff i ω *
          Set.indicator (Set.Ioc (data.times i.castSucc) (data.times i.succ))
            (fun _ : NNReal ↦ (1 : ℝ)) t :=
  rfl

/-- The partition strips of a predictable-step representation are
pairwise disjoint. -/
theorem PredictableStepRepresentation.not_mem_interval_of_ne
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) {i j : Fin data.n}
    (hji : j ≠ i) {t : NNReal}
    (ht : t ∈ Set.Ioc (data.times i.castSucc) (data.times i.succ)) :
    t ∉ Set.Ioc (data.times j.castSucc) (data.times j.succ) := by
  -- Compare the order of the two strips to see that their half-open intervals cannot overlap.
  rcases lt_or_gt_of_ne hji with hij | hij
  · have hji_le : j.succ ≤ i.castSucc := (Fin.succ_le_castSucc_iff).2 hij
    have hj_upper : data.times j.succ ≤ data.times i.castSucc :=
      data.times_strictMono.monotone hji_le
    exact fun hj_mem ↦ (not_lt_of_ge hj_mem.2) (lt_of_le_of_lt hj_upper ht.1)
  · have hij_le : i.succ ≤ j.castSucc := (Fin.succ_le_castSucc_iff).2 hij
    have hij_lower : data.times i.succ ≤ data.times j.castSucc :=
      data.times_strictMono.monotone hij_le
    exact fun hj_mem ↦ (not_lt_of_ge ht.2) (lt_of_le_of_lt hij_lower hj_mem.1)

/-- On any point of the `i`-th partition interval, the step process
attached to `data` takes the coefficient `data.coeff i`. -/
theorem PredictableStepRepresentation.toProcess_eq_coeff_of_mem_interval
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) (i : Fin data.n)
    {t : NNReal} (ht : t ∈ Set.Ioc (data.times i.castSucc) (data.times i.succ)) (ω : Ω) :
    data.toProcess t ω = data.coeff i ω := by
  -- Only the `i`-th strip can contain `t`, so every other indicator vanishes.
  rw [PredictableStepRepresentation.toProcess_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Set.indicator_of_mem ht, mul_one]
  · intro j _ hji
    have hj_not_mem := data.not_mem_interval_of_ne hji ht
    simp only [Set.indicator_of_notMem hj_not_mem, mul_zero]
  · simp

/-- Evaluating the process at the right endpoint of one partition strip
recovers the corresponding coefficient. -/
theorem PredictableStepRepresentation.toProcess_rightEndpoint_eq_coeff
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) (i : Fin data.n) (ω : Ω) :
    data.toProcess (data.times i.succ) ω = data.coeff i ω := by
  -- The right endpoint still belongs to the half-open strip `(tᵢ, tᵢ₊₁]`.
  have hi_mem : data.times i.succ ∈ Set.Ioc (data.times i.castSucc) (data.times i.succ) := by
    exact ⟨data.times_strictMono i.castSucc_lt_succ, le_rfl⟩
  exact data.toProcess_eq_coeff_of_mem_interval i hi_mem ω

/-- After the final partition time, the represented process vanishes. -/
theorem PredictableStepRepresentation.toProcess_eq_zero_of_last_lt
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) {t : NNReal}
    (ht : data.times (Fin.last data.n) < t) (ω : Ω) :
    data.toProcess t ω = 0 := by
  -- Every strip ends before `t`, so all indicators are zero.
  rw [PredictableStepRepresentation.toProcess_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi_upper : data.times i.succ ≤ data.times (Fin.last data.n) :=
    data.times_strictMono.monotone (Fin.le_last i.succ)
  have hi_not_mem : t ∉ Set.Ioc (data.times i.castSucc) (data.times i.succ) := by
    exact fun hi_mem ↦ (not_le_of_gt ht) (le_trans hi_mem.2 hi_upper)
  simp only [Set.indicator_of_notMem hi_not_mem, mul_zero]

/-- Every positive time up to the terminal partition point lies in one
of the strips of `data`. -/
theorem PredictableStepRepresentation.exists_mem_interval_of_pos_le_last
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) {t : NNReal}
    (ht_pos : 0 < t) (ht_last : t ≤ data.times (Fin.last data.n)) :
    ∃ i : Fin data.n, t ∈ Set.Ioc (data.times i.castSucc) (data.times i.succ) := by
  -- Pick the first partition index whose right endpoint is at least `t`.
  let P : ℕ → Prop := fun k ↦
    ∃ hk : k ≤ data.n, t ≤ data.times ⟨k, Nat.lt_succ_of_le hk⟩
  have h_exists : ∃ k, P k := ⟨data.n, ⟨le_rfl, by simpa only [Fin.last] using ht_last⟩⟩
  let m := Nat.find h_exists
  rcases Nat.find_spec h_exists with ⟨hm_le, hm_upper⟩
  have hm_pos : 0 < m := by
    by_contra hm_not_pos
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm_not_pos
    have ht_zero : t ≤ 0 := by
      simpa [m, hm_zero, data.times_zero] using hm_upper
    exact (not_le_of_gt ht_pos) ht_zero
  have hm_pred_lt : m - 1 < data.n := by
    exact lt_of_lt_of_le (Nat.pred_lt (Nat.ne_of_gt hm_pos)) hm_le
  let i : Fin data.n := ⟨m - 1, hm_pred_lt⟩
  have hprev_not : ¬ t ≤ data.times i.castSucc := by
    intro hprev
    have hprev_mem : P (m - 1) := by
      refine ⟨le_trans (Nat.pred_le _) hm_le, ?_⟩
      simpa [i]
        using hprev
    exact Nat.not_lt_of_ge (Nat.find_min' h_exists hprev_mem) (Nat.pred_lt (Nat.ne_of_gt hm_pos))
  have hlower : data.times i.castSucc < t := lt_of_not_ge hprev_not
  have hupper : t ≤ data.times i.succ := by
    have hi_succ : i.succ = ⟨m, Nat.lt_succ_of_le hm_le⟩ := by
      ext
      exact Nat.sub_add_cancel (Nat.succ_le_of_lt hm_pos)
    simpa [hi_succ] using hm_upper
  exact ⟨i, ⟨hlower, hupper⟩⟩

/-- If `(u, v]` is contained in one original strip, then the
represented process is constant there with value `data.coeff i`. -/
theorem PredictableStepRepresentation.toProcess_eq_coeff_of_subinterval
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) (i : Fin data.n)
    {u v t : NNReal} (hu : data.times i.castSucc ≤ u) (hv : v ≤ data.times i.succ)
    (ht : t ∈ Set.Ioc u v) (ω : Ω) :
    data.toProcess t ω = data.coeff i ω := by
  -- The point `t` still lies in the original strip `(tᵢ, tᵢ₊₁]`.
  refine data.toProcess_eq_coeff_of_mem_interval i ?_ ω
  exact ⟨lt_of_le_of_lt hu ht.1, le_trans ht.2 hv⟩

/-- On an interval that contains no partition boundary of `data` in
its interior, the represented process is a single bounded `ℱ u`-measurable coefficient. -/
theorem PredictableStepRepresentation.exists_bddMeasurable_eq_on_Ioc_of_no_boundary
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) {u v : NNReal}
    (huv : u < v) (hboundary : ∀ i : Fin data.n, data.times i.succ ∉ Set.Ioo u v) :
    ∃ g : Ω → ℝ,
      Measurable[ℱ u] g ∧
      (∃ C : ℝ, ∀ ω, |g ω| ≤ C) ∧
      ∀ ⦃t : NNReal⦄, t ∈ Set.Ioc u v → data.toProcess t = g := by
  by_cases h_last : v ≤ data.times (Fin.last data.n)
  · -- Use the active strip to obtain measurability at its new left endpoint.
    have hv_pos : 0 < v := lt_of_le_of_lt bot_le huv
    obtain ⟨i, hvi⟩ := data.exists_mem_interval_of_pos_le_last hv_pos h_last
    have hleft : data.times i.castSucc ≤ u := by
      by_contra hleft_not
      have hu_left : u < data.times i.castSucc := lt_of_not_ge hleft_not
      have hleft_not_mem : data.times i.castSucc ∉ Set.Ioo u v := by
        by_cases hi_zero : (i : ℕ) = 0
        · have hcast : i.castSucc = 0 := by
            ext
            simp [hi_zero]
          exact fun hi_mem ↦
            (not_lt_of_ge (show (0 : NNReal) ≤ u from bot_le))
              (by simpa [hcast, data.times_zero] using hi_mem.1)
        · have hi_val_ne_zero : (i : ℕ) ≠ 0 := by
            exact hi_zero
          have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi_val_ne_zero
          let j : Fin data.n :=
            ⟨i.1 - 1, lt_of_lt_of_le (Nat.pred_lt hi_val_ne_zero) (Nat.le_of_lt i.2)⟩
          have hj : j.succ = i.castSucc := by
            ext
            exact Nat.sub_add_cancel (Nat.succ_le_of_lt hi_pos)
          simpa [hj] using hboundary j
      exact hleft_not_mem ⟨hu_left, hvi.1⟩
    refine ⟨data.coeff i, ?_, ?_, ?_⟩
    · -- Transport measurability from the old left endpoint to the new one via filtration
      -- monotonicity.
      exact (data.coeff_measurable i).mono (ℱ.mono hleft) le_rfl
    · exact data.coeff_bounded i
    · intro t ht
      funext ω
      exact data.toProcess_eq_coeff_of_subinterval i hleft hvi.2 ht ω
  · have hlast_lt_v : data.times (Fin.last data.n) < v := lt_of_not_ge h_last
    refine ⟨0, ?_, ⟨0, fun _ ↦ by simp⟩, ?_⟩
    · exact measurable_const
    intro t ht
    funext ω
    -- If `t` were not past the final boundary, some strip right endpoint would lie in `(u, v)`.
    have ht_last : data.times (Fin.last data.n) < t := by
      by_contra ht_not
      have ht_le_last : t ≤ data.times (Fin.last data.n) := le_of_not_gt ht_not
      have ht_pos : 0 < t := lt_of_le_of_lt bot_le ht.1
      obtain ⟨i, hti⟩ := data.exists_mem_interval_of_pos_le_last ht_pos ht_le_last
      have hi_upper : data.times i.succ < v := by
        exact lt_of_le_of_lt (data.times_strictMono.monotone (Fin.le_last i.succ)) hlast_lt_v
      exact (hboundary i) ⟨lt_of_lt_of_le ht.1 hti.2, hi_upper⟩
    exact data.toProcess_eq_zero_of_last_lt ht_last ω

private def zeroPredictableStepRepresentation (ℱ : Filtration NNReal mΩ) :
    PredictableStepRepresentation ℱ where
  n := 0
  times := fun _ ↦ 0
  coeff := fun i ↦ Fin.elim0 i
  times_zero := rfl
  times_strictMono := by
    intro i j hij
    fin_cases i
    fin_cases j
    cases hij
  coeff_bounded := by
    intro i
    exact Fin.elim0 i
  coeff_measurable := by
    intro i
    exact Fin.elim0 i

private theorem zeroPredictableStepRepresentation_toProcess (ℱ : Filtration NNReal mΩ) :
    (zeroPredictableStepRepresentation ℱ).toProcess = 0 := by
  funext t ω
  simp [zeroPredictableStepRepresentation, PredictableStepRepresentation.toProcess]

private def smulPredictableStepRepresentation {ℱ : Filtration NNReal mΩ} (a : ℝ)
    (data : PredictableStepRepresentation ℱ) : PredictableStepRepresentation ℱ where
  n := data.n
  times := data.times
  coeff := fun i ω ↦ a * data.coeff i ω
  times_zero := data.times_zero
  times_strictMono := data.times_strictMono
  coeff_bounded := by
    intro i
    rcases data.coeff_bounded i with ⟨C, hC⟩
    refine ⟨|a| * C, ?_⟩
    intro ω
    calc
      |a * data.coeff i ω| = |a| * |data.coeff i ω| := by simp [abs_mul]
      _ ≤ |a| * C := mul_le_mul_of_nonneg_left (hC ω) (abs_nonneg a)
  coeff_measurable := by
    intro i
    exact Measurable.const_mul (data.coeff_measurable i) a

private theorem smulPredictableStepRepresentation_toProcess {ℱ : Filtration NNReal mΩ} (a : ℝ)
    (data : PredictableStepRepresentation ℱ) :
    (smulPredictableStepRepresentation a data).toProcess = a • data.toProcess := by
  funext t ω
  change
    ∑ i,
      (a * data.coeff i ω) *
        Set.indicator (Set.Ioc (data.times i.castSucc) (data.times i.succ))
          (fun _ : NNReal ↦ (1 : ℝ)) t =
      a *
        ∑ i,
          data.coeff i ω *
            Set.indicator (Set.Ioc (data.times i.castSucc) (data.times i.succ))
              (fun _ : NNReal ↦ (1 : ℝ)) t
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  ring

/-- No element of a finite ordered set lies strictly between two
consecutive values of its increasing `orderEmbOfFin` enumeration. -/
private theorem not_mem_Ioo_between_orderEmbOfFin_consecutive
    (B : Finset NNReal) {n : ℕ} (hB : B.card = n + 1) (i : Fin n) {x : NNReal} (hx : x ∈ B) :
    x ∉ Set.Ioo (B.orderEmbOfFin hB i.castSucc) (B.orderEmbOfFin hB i.succ) := by
  -- Pull `x` back to its index in the increasing enumeration, then compare indices.
  intro hxIoo
  let j : Fin (n + 1) := (B.orderIsoOfFin hB).symm ⟨x, hx⟩
  have hjx : B.orderEmbOfFin hB j = x := by
    change ((B.orderIsoOfFin hB) j : NNReal) = x
    have happly :
        ((B.orderIsoOfFin hB) ((B.orderIsoOfFin hB).symm ⟨x, hx⟩) : B) = ⟨x, hx⟩ :=
      (B.orderIsoOfFin hB).apply_symm_apply ⟨x, hx⟩
    simpa [j] using congrArg Subtype.val happly
  have hij_left : i.castSucc < j := by
    exact (B.orderEmbOfFin hB).lt_iff_lt.mp (by simpa [hjx] using hxIoo.1)
  have hij_right : j < i.succ := by
    exact (B.orderEmbOfFin hB).lt_iff_lt.mp (by simpa [hjx] using hxIoo.2)
  have hij_left_nat : (i : ℕ) < (j : ℕ) := by
    change ((i.castSucc : Fin (n + 1)) : ℕ) < (j : ℕ)
    exact hij_left
  have hij_right_nat : (j : ℕ) < (i : ℕ) + 1 := by
    change (j : ℕ) < ((i.succ : Fin (n + 1)) : ℕ)
    exact hij_right
  omega

/-- Every element of a finite ordered set is bounded above by the
last value of its increasing `orderEmbOfFin` enumeration. -/
private theorem le_orderEmbOfFin_last_of_mem
    (B : Finset NNReal) {n : ℕ} (hB : B.card = n + 1) {x : NNReal} (hx : x ∈ B) :
    x ≤ B.orderEmbOfFin hB (Fin.last n) := by
  -- Compare the index of `x` with the last index of the enumeration.
  let j : Fin (n + 1) := (B.orderIsoOfFin hB).symm ⟨x, hx⟩
  have hjx : B.orderEmbOfFin hB j = x := by
    change ((B.orderIsoOfFin hB) j : NNReal) = x
    have happly :
        ((B.orderIsoOfFin hB) ((B.orderIsoOfFin hB).symm ⟨x, hx⟩) : B) = ⟨x, hx⟩ :=
      (B.orderIsoOfFin hB).apply_symm_apply ⟨x, hx⟩
    simpa [j] using congrArg Subtype.val happly
  have hj_last : j ≤ Fin.last n := Fin.le_last j
  simpa [hjx] using (B.orderEmbOfFin hB).monotone hj_last

private theorem add_mem_predictableSimpleProcesses {ℱ : Filtration NNReal mΩ} {H K : NNReal → Ω → ℝ}
    (hH : ∃ representation : PredictableStepRepresentation ℱ, H = representation.toProcess)
    (hK : ∃ representation : PredictableStepRepresentation ℱ, K = representation.toProcess) :
    ∃ representation : PredictableStepRepresentation ℱ,
      H + K = representation.toProcess := by
  classical
  rcases hH with ⟨dataH, rfl⟩
  rcases hK with ⟨dataK, rfl⟩
  let B : Finset NNReal :=
    Finset.image dataH.times Finset.univ ∪ Finset.image dataK.times Finset.univ
  have hB0 : (0 : NNReal) ∈ B := by
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, dataH.times_zero⟩
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨0, hB0⟩
  let nRef : ℕ := B.card - 1
  have hBcard : B.card = nRef + 1 := by
    have hcard : B.card = (B.card - 1) + 1 := by
      omega
    simpa [nRef] using hcard
  let times : Fin (nRef + 1) → NNReal := B.orderEmbOfFin hBcard
  have hTimesZero : times 0 = 0 := by
    have hBmin : B.min' (Finset.card_pos.mp hBpos) = 0 := by
      refine (Finset.min'_eq_iff (s := B) (H := Finset.card_pos.mp hBpos) 0).2 ?_
      constructor
      · exact hB0
      · intro b hb
        exact bot_le
    calc
      times 0 = B.min' (Finset.card_pos.mp hBpos) := by
        have hzero :=
          Finset.orderEmbOfFin_zero (s := B) hBcard (by simpa [hBcard] using hBpos)
        simpa [times] using hzero
      _ = 0 := hBmin
  have hTimesStrictMono : StrictMono times := (B.orderEmbOfFin hBcard).strictMono
  have strip_spec (data : PredictableStepRepresentation ℱ)
      (hB : ∀ j : Fin data.n, data.times j.succ ∈ B) (i : Fin nRef) :
      Measurable[ℱ (times i.castSucc)] (data.toProcess (times i.succ)) ∧
      (∃ C : ℝ, ∀ ω, |data.toProcess (times i.succ) ω| ≤ C) ∧
      ∀ ⦃t⦄, t ∈ Set.Ioc (times i.castSucc) (times i.succ) →
        data.toProcess t = data.toProcess (times i.succ) := by
    have huv := hTimesStrictMono i.castSucc_lt_succ
    obtain ⟨g, hg, hb, heq⟩ := data.exists_bddMeasurable_eq_on_Ioc_of_no_boundary huv
      (fun j ↦ not_mem_Ioo_between_orderEmbOfFin_consecutive B hBcard i (hB j))
    rw [heq ⟨huv, le_rfl⟩]
    exact ⟨hg, hb, heq⟩
  let coeffH (i : Fin nRef) := dataH.toProcess (times i.succ)
  let coeffK (i : Fin nRef) := dataK.toProcess (times i.succ)
  have hH := strip_spec dataH (fun j ↦ Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩))
  have hK := strip_spec dataK (fun j ↦ Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩))
  let coeff : Fin nRef → Ω → ℝ := fun i ω ↦ coeffH i ω + coeffK i ω
  have hCoeffBounded : ∀ i, ∃ C : ℝ, ∀ ω, |coeff i ω| ≤ C := by
    intro i
    rcases (hH i).2.1 with ⟨CH, hCH⟩
    rcases (hK i).2.1 with ⟨CK, hCK⟩
    refine ⟨|CH| + |CK|, ?_⟩
    intro ω
    have hHle : |coeffH i ω| ≤ |CH| := le_trans (hCH ω) (le_abs_self CH)
    have hKle : |coeffK i ω| ≤ |CK| := le_trans (hCK ω) (le_abs_self CK)
    have htriangle : |coeffH i ω + coeffK i ω| ≤ |coeffH i ω| + |coeffK i ω| := by
      simpa [Real.norm_eq_abs] using norm_add_le (coeffH i ω) (coeffK i ω)
    calc
      |coeff i ω| = |coeffH i ω + coeffK i ω| := rfl
      _ ≤ |coeffH i ω| + |coeffK i ω| := htriangle
      _ ≤ |CH| + |CK| := add_le_add hHle hKle
  have hCoeffMeasurable : ∀ i, Measurable[ℱ (times i.castSucc)] (coeff i) := by
    intro i
    exact ((hH i).1).add ((hK i).1)
  let refined : PredictableStepRepresentation ℱ :=
    { n := nRef
      times := times
      coeff := coeff
      times_zero := hTimesZero
      times_strictMono := hTimesStrictMono
      coeff_bounded := hCoeffBounded
      coeff_measurable := hCoeffMeasurable }
  have hLastH_le : dataH.times (Fin.last dataH.n) ≤ times (Fin.last nRef) := by
    apply le_orderEmbOfFin_last_of_mem (B := B) (hB := hBcard)
    apply Finset.mem_union_left
    exact Finset.mem_image.2 ⟨Fin.last dataH.n, Finset.mem_univ _, rfl⟩
  have hLastK_le : dataK.times (Fin.last dataK.n) ≤ times (Fin.last nRef) := by
    apply le_orderEmbOfFin_last_of_mem (B := B) (hB := hBcard)
    apply Finset.mem_union_right
    exact Finset.mem_image.2 ⟨Fin.last dataK.n, Finset.mem_univ _, rfl⟩
  refine ⟨refined, ?_⟩
  funext t ω
  by_cases hAfter : times (Fin.last nRef) < t
  · -- After the last refined boundary, every old and new strip indicator vanishes.
    have hHzero : dataH.toProcess t ω = 0 := by
      exact dataH.toProcess_eq_zero_of_last_lt (lt_of_le_of_lt hLastH_le hAfter) ω
    have hKzero : dataK.toProcess t ω = 0 := by
      exact dataK.toProcess_eq_zero_of_last_lt (lt_of_le_of_lt hLastK_le hAfter) ω
    have hRefZero : refined.toProcess t ω = 0 := by
      exact refined.toProcess_eq_zero_of_last_lt hAfter ω
    simp [hHzero, hKzero, hRefZero]
  · by_cases ht0 : t = 0
    · -- At time `0`, all half-open interval indicators vanish.
      subst ht0
      simp [PredictableStepRepresentation.toProcess_apply, refined, times, coeff]
    · -- On an active refined strip, both old processes are constant and add to the new
      -- coefficient by construction.
      have ht_pos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht0)
      have ht_le_last : t ≤ times (Fin.last nRef) := le_of_not_gt hAfter
      obtain ⟨i, hti⟩ := refined.exists_mem_interval_of_pos_le_last ht_pos ht_le_last
      have hH_eq : dataH.toProcess t ω = coeffH i ω := by
        exact congrFun ((hH i).2.2 hti) ω
      have hK_eq : dataK.toProcess t ω = coeffK i ω := by
        exact congrFun ((hK i).2.2 hti) ω
      calc
        dataH.toProcess t ω + dataK.toProcess t ω = coeff i ω := by
          simp [coeff, hH_eq, hK_eq]
        _ = refined.toProcess t ω := by
          symm
          exact refined.toProcess_eq_coeff_of_mem_interval i hti ω

/-- The vector space `𝓔` of predictable simple processes is the subspace of
real-valued processes on `Ω × [0, ∞)` that admit a finite piecewise-constant representation
`H_t(ω) = ∑ i h_i(ω) 1_(tᵢ,tᵢ₊₁](t)` with bounded coefficients `h_i` that are measurable with
respect to the preceding filtration time. -/
def predictableSimpleProcesses (ℱ : Filtration NNReal mΩ) : Submodule ℝ (NNReal → Ω → ℝ) where
  carrier := {H | ∃ representation : PredictableStepRepresentation ℱ, H = representation.toProcess}
  zero_mem' := by
    refine ⟨zeroPredictableStepRepresentation ℱ, ?_⟩
    exact (zeroPredictableStepRepresentation_toProcess ℱ).symm
  add_mem' := by
    intro H K hH hK
    exact add_mem_predictableSimpleProcesses hH hK
  smul_mem' := by
    intro a H hH
    rcases hH with ⟨data, rfl⟩
    refine ⟨smulPredictableStepRepresentation a data, ?_⟩
    symm
    exact smulPredictableStepRepresentation_toProcess a data

/-- The submodule of real-valued predictable simple processes. -/
abbrev PredictableSimpleProcess (ℱ : Filtration NNReal mΩ) :=
  predictableSimpleProcesses ℱ

namespace PredictableSimpleProcess

/-- Every predictable simple process admits a finite predictable-step representation. -/
theorem exists_representation {ℱ : Filtration NNReal mΩ} (H : PredictableSimpleProcess ℱ) :
    ∃ representation : PredictableStepRepresentation ℱ, (H : NNReal → Ω → ℝ) = representation.toProcess :=
  H.2

end PredictableSimpleProcess

/-- Every predictable-step datum defines an element of `predictableSimpleProcesses ℱ`. -/
theorem PredictableStepRepresentation.mem_predictableSimpleProcesses {ℱ : Filtration NNReal mΩ}
    (data : PredictableStepRepresentation ℱ) :
    data.toProcess ∈ predictableSimpleProcesses ℱ :=
  ⟨data, rfl⟩

/-- Every predictable-step datum defines a canonical predictable simple process. -/
noncomputable def PredictableStepRepresentation.toPredictableSimpleProcess
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) :
    PredictableSimpleProcess ℱ :=
  ⟨data.toProcess, data.mem_predictableSimpleProcesses⟩

/-- Coercing the canonical predictable simple process attached to a representation recovers the
underlying process. -/
@[simp] theorem PredictableStepRepresentation.toPredictableSimpleProcess_coe
    {ℱ : Filtration NNReal mΩ} (data : PredictableStepRepresentation ℱ) :
    (data.toPredictableSimpleProcess : NNReal → Ω → ℝ) = data.toProcess :=
  rfl

/-- A coefficient that is `ℱ a`-measurable stays predictable when it
is supported on the strip `(a, b]`. -/
private theorem measurable_uncurry_mul_indicator_Ioc {ℱ : Filtration NNReal mΩ}
    {a b : NNReal} {f : Ω → ℝ} (hf : Measurable[ℱ a] f) :
    Measurable[ℱ.predictable]
      (Function.uncurry fun t ω ↦
        f ω * Set.indicator (Set.Ioc a b) (fun _ : NNReal ↦ (1 : ℝ)) t) := by
  intro s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · -- When `0 ∈ s`, points outside the strip belong to the preimage automatically.
    have hpreimage :
        (Function.uncurry
            (fun t ω ↦ f ω * Set.indicator (Set.Ioc a b) (fun _ : NNReal ↦ (1 : ℝ)) t)) ⁻¹' s =
          (Set.Ioc a b ×ˢ (f ⁻¹' s)) ∪ (Set.Ioc a b ×ˢ (Set.univ : Set Ω))ᶜ := by
      ext p
      rcases p with ⟨t, ω⟩
      by_cases ht : t ∈ Set.Ioc a b
      · simp [Function.uncurry, ht]
      · simp [Function.uncurry, ht, h0]
    rw [hpreimage]
    refine (measurableSet_predictable_Ioc_prod a b (hf hs)).union ?_
    exact (measurableSet_predictable_Ioc_prod a b
      (MeasurableSet.univ : MeasurableSet[ℱ a] (Set.univ : Set Ω))).compl
  · -- When `0 ∉ s`, the preimage is exactly the strip paired with the coefficient preimage.
    have hpreimage :
        (Function.uncurry
            (fun t ω ↦ f ω * Set.indicator (Set.Ioc a b) (fun _ : NNReal ↦ (1 : ℝ)) t)) ⁻¹' s =
          Set.Ioc a b ×ˢ (f ⁻¹' s) := by
      ext p
      rcases p with ⟨t, ω⟩
      by_cases ht : t ∈ Set.Ioc a b
      · simp [Function.uncurry, ht]
      · simp [Function.uncurry, ht, h0]
    rw [hpreimage]
    exact measurableSet_predictable_Ioc_prod a b (hf hs)

/-- The process encoded by a predictable-step representation is
predictable. -/
theorem PredictableStepRepresentation.isPredictable_toProcess {ℱ : Filtration NNReal mΩ}
    (data : PredictableStepRepresentation ℱ) :
    IsStronglyPredictable ℱ data.toProcess := by
  -- Reduce the claim to measurable preimages of the finite strip decomposition on `Ω × [0, ∞)`.
  have hmeas :
      Measurable[ℱ.predictable] (Function.uncurry data.toProcess) := by
    change
      Measurable[ℱ.predictable]
        (fun p : NNReal × Ω ↦
          ∑ i,
            data.coeff i p.2 *
              Set.indicator (Set.Ioc (data.times i.castSucc) (data.times i.succ))
                (fun _ : NNReal ↦ (1 : ℝ)) p.1)
    refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
    exact measurable_uncurry_mul_indicator_Ioc (ℱ := ℱ) (b := data.times i.succ)
      (data.coeff_measurable i)
  exact hmeas.stronglyMeasurable

-- Proof sketch: a predictable-step representation is measurable with respect to the predictable
-- σ-algebra because each rectangle `(t_i, t_{i+1}] × A` with `A ∈ ℱ t_i` is predictable, and
-- finite linear combinations preserve predictability.
/-- Every element of `predictableSimpleProcesses ℱ` is predictable in mathlib's canonical
sense. -/
theorem isPredictable_of_mem_predictableSimpleProcesses {ℱ : Filtration NNReal mΩ} {H : NNReal → Ω → ℝ}
    (hH : H ∈ predictableSimpleProcesses ℱ) :
    IsStronglyPredictable ℱ H := by
  rcases hH with ⟨data, rfl⟩
  -- Use the chosen step representation directly; predictability was proved at the representation
  -- level to keep the outer theorem a short wrapper.
  simpa using data.isPredictable_toProcess

/-- Every predictable simple process is predictable in mathlib's canonical sense. -/
theorem PredictableSimpleProcess.isPredictable {ℱ : Filtration NNReal mΩ}
    (H : PredictableSimpleProcess ℱ) :
    IsStronglyPredictable ℱ (H : NNReal → Ω → ℝ) :=
  isPredictable_of_mem_predictableSimpleProcesses H.2

/-- The deterministic-time cutoff of a process at time `t` is
`(s, ω) ↦ H s ω 1_{ {s ≤ t} }`. -/
noncomputable def cutoffBeforeDeterministicTime (t : NNReal) (H : NNReal → Ω → ℝ) : NNReal → Ω → ℝ :=
  fun s ω ↦ if s ≤ t then H s ω else 0

/-- On a refined predictable-step partition with a boundary at the cutoff time `t`, zeroing
coefficients on the intervals after `t` realizes the deterministic cutoff. -/
private theorem exists_cutoffRepresentation_of_refinedPartition
    {ℱ : Filtration NNReal mΩ}
    (representation : MeasureTheory.PredictableStepRepresentation ℱ)
    {nRef : ℕ}
    (times : Fin (nRef + 1) → NNReal)
    (hTimesZero : times 0 = 0)
    (hTimesStrictMono : StrictMono times)
    (coeff : Fin nRef → Ω → ℝ)
    (hCoeffMeasurable : ∀ i : Fin nRef, Measurable[ℱ (times i.castSucc)] (coeff i))
    (hCoeffBounded : ∀ i : Fin nRef, ∃ C : ℝ, ∀ ω, |coeff i ω| ≤ C)
    (hCoeffEq :
      ∀ i : Fin nRef, ∀ ⦃s : NNReal⦄, s ∈ Set.Ioc (times i.castSucc) (times i.succ) →
        representation.toProcess s = coeff i)
    (t : NNReal)
    (hLastGeT : t ≤ times (Fin.last nRef))
    (hLeftOfCutoff : ∀ i : Fin nRef, ¬ times i.succ ≤ t → t ≤ times i.castSucc) :
    ∃ cutoff : MeasureTheory.PredictableStepRepresentation ℱ,
      cutoff.toProcess = cutoffBeforeDeterministicTime t representation.toProcess := by
  let coeffCut : Fin nRef → Ω → ℝ := fun i ω ↦ if times i.succ ≤ t then coeff i ω else 0
  have hCoeffCutMeasurable :
      ∀ i : Fin nRef, Measurable[ℱ (times i.castSucc)] (coeffCut i) := by
    intro i
    by_cases hi : times i.succ ≤ t
    · simp [coeffCut, hi, hCoeffMeasurable i]
    · simp [coeffCut, hi]
  have hCoeffCutBounded : ∀ i : Fin nRef, ∃ C : ℝ, ∀ ω, |coeffCut i ω| ≤ C := by
    intro i
    by_cases hi : times i.succ ≤ t
    · rcases hCoeffBounded i with ⟨C, hC⟩
      exact ⟨C, by
        intro ω
        simpa [coeffCut, hi] using hC ω⟩
    · refine ⟨0, ?_⟩
      intro ω
      simp [coeffCut, hi]
  let cutoff : MeasureTheory.PredictableStepRepresentation ℱ :=
    { n := nRef
      times := times
      coeff := coeffCut
      times_zero := hTimesZero
      times_strictMono := hTimesStrictMono
      coeff_bounded := hCoeffCutBounded
      coeff_measurable := hCoeffCutMeasurable }
  refine ⟨cutoff, ?_⟩
  funext s ω
  by_cases hAfter : times (Fin.last nRef) < s
  · have hCutZero : cutoff.toProcess s ω = 0 := by
      exact cutoff.toProcess_eq_zero_of_last_lt hAfter ω
    have hsNotLe : ¬ s ≤ t := by
      exact not_le_of_gt (lt_of_le_of_lt hLastGeT hAfter)
    simp [cutoffBeforeDeterministicTime, hCutZero, hsNotLe]
  · by_cases hs0 : s = 0
    · subst hs0
      simp [MeasureTheory.PredictableStepRepresentation.toProcess_apply,
        cutoffBeforeDeterministicTime]
    · have hsPos : 0 < s := by
        exact lt_of_le_of_ne bot_le (by simpa [eq_comm] using hs0)
      have hsLast : s ≤ times (Fin.last nRef) := le_of_not_gt hAfter
      obtain ⟨i, hsi⟩ := cutoff.exists_mem_interval_of_pos_le_last hsPos hsLast
      have hCutCoeff : cutoff.toProcess s ω = coeffCut i ω := by
        exact cutoff.toProcess_eq_coeff_of_mem_interval i hsi ω
      by_cases hi : times i.succ ≤ t
      · have hsLeT : s ≤ t := le_trans hsi.2 hi
        have hRepCoeff : representation.toProcess s ω = coeff i ω := by
          exact congrFun (hCoeffEq i hsi) ω
        simp [cutoffBeforeDeterministicTime, hCutCoeff, coeffCut, hi, hsLeT, hRepCoeff]
      · have hsNotLe : ¬ s ≤ t := by
          exact not_le_of_gt (lt_of_le_of_lt (hLeftOfCutoff i hi) hsi.1)
        simp [cutoffBeforeDeterministicTime, hCutCoeff, coeffCut, hi, hsNotLe]

/-- Inserting a deterministic time `t` into a predictable-step
partition yields a predictable-step representation of the cutoff process `H · 1_[0,t]`. -/
private theorem exists_predictableStepRepresentation_cutoffBefore
    {ℱ : Filtration NNReal mΩ}
    (representation : MeasureTheory.PredictableStepRepresentation ℱ)
    (t : NNReal) :
    ∃ cutoff : MeasureTheory.PredictableStepRepresentation ℱ,
      cutoff.toProcess = cutoffBeforeDeterministicTime t representation.toProcess := by
  let B : Finset NNReal := insert t (Finset.image representation.times Finset.univ)
  have hBt : t ∈ B := Finset.mem_insert_self t _
  have hB0 : (0 : NNReal) ∈ B := by
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨0, Finset.mem_univ _, representation.times_zero⟩)
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨0, hB0⟩
  let nRef : ℕ := B.card - 1
  have hBcard : B.card = nRef + 1 := by
    have hcard : B.card = (B.card - 1) + 1 := by
      omega
    simpa [nRef] using hcard
  let times : Fin (nRef + 1) → NNReal := B.orderEmbOfFin hBcard
  have hTimesZero : times 0 = 0 := by
    have hBpos' : 0 < nRef + 1 := Nat.zero_lt_succ _
    have hBmin : B.min' (Finset.card_pos.mp hBpos) = 0 := by
      refine (Finset.min'_eq_iff (s := B) (H := Finset.card_pos.mp hBpos) 0).2 ?_
      constructor
      · exact hB0
      · intro b hb
        exact bot_le
    calc
      times 0 = B.min' (Finset.card_pos.mp hBpos) := by
        simpa [times] using Finset.orderEmbOfFin_zero (s := B) hBcard hBpos'
      _ = 0 := hBmin
  have hTimesStrictMono : StrictMono times := (B.orderEmbOfFin hBcard).strictMono
  have hStrip :
      ∀ i : Fin nRef,
        ∃ g : Ω → ℝ,
          Measurable[ℱ (times i.castSucc)] g ∧
          (∃ C : ℝ, ∀ ω, |g ω| ≤ C) ∧
          ∀ ⦃s : NNReal⦄, s ∈ Set.Ioc (times i.castSucc) (times i.succ) →
            representation.toProcess s = g := by
    intro i
    have huv : times i.castSucc < times i.succ := hTimesStrictMono i.castSucc_lt_succ
    have hboundary :
        ∀ j : Fin representation.n,
          representation.times j.succ ∉ Set.Ioo (times i.castSucc) (times i.succ) := by
      intro j
      apply not_mem_Ioo_between_orderEmbOfFin_consecutive (B := B) (hB := hBcard) (i := i)
      exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j.succ, Finset.mem_univ _, rfl⟩)
    exact representation.exists_bddMeasurable_eq_on_Ioc_of_no_boundary huv hboundary
  let coeff : Fin nRef → Ω → ℝ := fun i ↦ Classical.choose (hStrip i)
  have hCoeffMeasurable : ∀ i : Fin nRef, Measurable[ℱ (times i.castSucc)] (coeff i) := by
    intro i
    exact (Classical.choose_spec (hStrip i)).1
  have hCoeffBounded : ∀ i : Fin nRef, ∃ C : ℝ, ∀ ω, |coeff i ω| ≤ C := by
    intro i
    exact (Classical.choose_spec (hStrip i)).2.1
  have hCoeffEq :
      ∀ i : Fin nRef, ∀ ⦃s : NNReal⦄, s ∈ Set.Ioc (times i.castSucc) (times i.succ) →
        representation.toProcess s = coeff i := by
    intro i s hs
    exact (Classical.choose_spec (hStrip i)).2.2 hs
  have hLastGeT : t ≤ times (Fin.last nRef) := by
    exact le_orderEmbOfFin_last_of_mem (B := B) (hB := hBcard) hBt
  have hLeftOfCutoff : ∀ i : Fin nRef, ¬ times i.succ ≤ t → t ≤ times i.castSucc := by
    intro i hi
    have hNotMem :=
      not_mem_Ioo_between_orderEmbOfFin_consecutive (B := B) (hB := hBcard) (i := i) hBt
    have htLtRight : t < times i.succ := lt_of_not_ge hi
    exact le_of_not_gt fun htLeftLt ↦ hNotMem ⟨htLeftLt, htLtRight⟩
  exact
    exists_cutoffRepresentation_of_refinedPartition representation times hTimesZero
      hTimesStrictMono coeff hCoeffMeasurable hCoeffBounded hCoeffEq t hLastGeT hLeftOfCutoff

/-- The deterministic cutoff of a predictable simple process at time `t` is a predictable simple
process with underlying function `(s, ω) ↦ H s ω 1_{ {s ≤ t} }`. -/
noncomputable def PredictableSimpleProcess.cutoffBefore
    {ℱ : Filtration NNReal mΩ} (K : PredictableSimpleProcess ℱ) (t : NNReal) :
    PredictableSimpleProcess ℱ :=
  ⟨cutoffBeforeDeterministicTime t K, by
    obtain ⟨representation, hRepresentation⟩ := PredictableSimpleProcess.exists_representation K
    obtain ⟨cutoff, hCutoff⟩ := exists_predictableStepRepresentation_cutoffBefore representation t
    exact ⟨cutoff, (congrArg (cutoffBeforeDeterministicTime t) hRepresentation).trans hCutoff.symm⟩⟩

/-- The underlying function of the cutoff predictable simple process is the pointwise
deterministic truncation. -/
@[simp] theorem PredictableSimpleProcess.cutoffBefore_coe
    {ℱ : Filtration NNReal mΩ} (K : PredictableSimpleProcess ℱ) (t : NNReal) :
    (PredictableSimpleProcess.cutoffBefore K t : NNReal → Ω → ℝ) = cutoffBeforeDeterministicTime t K :=
  rfl

end MeasureTheory
