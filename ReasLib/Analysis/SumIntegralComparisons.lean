module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped Interval

/-- For integers `a ≤ b`, the sum of integer samples of a continuous antitone real function
on `[a - 1, b + 1]` lies between its integrals over `[a, b + 1]` and `[a - 1, b]`. -/
theorem sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn
    (f : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (h_cont : ContinuousOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ))))
    (h_anti : AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ)))) :
    ((∫ t in (a : ℝ)..(((b + 1 : ℤ) : ℝ)), f t) ≤
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ))) ∧
      (Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) ≤
        ∫ t in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f t) := by
  have _ := h_cont
  let n : ℕ := (b + 1 - a).toNat
  have h_nonneg : 0 ≤ b + 1 - a := by
    linarith
  have h_right : a + n = b + 1 := by
    dsimp [n]
    rw [← Int.toNat_of_nonneg h_nonneg]
    omega
  have h_left : a - 1 + n = b := by
    dsimp [n]
    rw [← Int.toNat_of_nonneg h_nonneg]
    omega
  have h_end_right : (a : ℝ) + n = ((b + 1 : ℤ) : ℝ) := by
    exact_mod_cast h_right
  have h_end_left : (((a - 1 : ℤ) : ℝ)) + n = (b : ℝ) := by
    exact_mod_cast h_left
  -- Reindex the integer sum to the `Finset.range n` shape expected by mathlib's comparison API.
  have h_sum_eq :
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) =
        Finset.sum (Finset.range n) (fun i ↦ f ((a + i : ℤ) : ℝ)) := by
    dsimp [n]
    rw [Int.Icc_eq_finset_map]
    rw [Finset.sum_map]
    rfl
  -- Restrict antitonicity to the two shifted integration intervals.
  have h_left_window : AntitoneOn f (Set.Icc (a : ℝ) (((b + 1 : ℤ) : ℝ))) := by
    refine h_anti.mono ?_
    intro x hx
    refine ⟨?_, hx.2⟩
    exact le_trans (by norm_num) hx.1
  have h_right_window : AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (b : ℝ)) := by
    refine h_anti.mono ?_
    intro x hx
    refine ⟨hx.1, ?_⟩
    exact le_trans hx.2 (by norm_num)
  have h_left_window' : AntitoneOn f (Set.Icc (a : ℝ) ((a : ℝ) + n)) := by
    rw [h_end_right]
    exact h_left_window
  have h_right_window' :
      AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) ((((a - 1 : ℤ) : ℝ)) + n)) := by
    rw [h_end_left]
    exact h_right_window
  constructor
  · -- On `[a, b + 1]`, the integral is bounded above by the sum of the left endpoint samples.
    calc
      (∫ t in (a : ℝ)..(((b + 1 : ℤ) : ℝ)), f t)
          = ∫ t in (a : ℝ)..((a : ℝ) + n), f t := by rw [h_end_right]
      _ ≤ Finset.sum (Finset.range n) (fun i ↦ f ((a : ℝ) + i)) := by
        exact h_left_window'.integral_le_sum
      _ = Finset.sum (Finset.range n) (fun i ↦ f ((a + i : ℤ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp
      _ = Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) := h_sum_eq.symm
  · -- On `[a - 1, b]`, the same comparison with right endpoints yields the reverse bound.
    calc
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ))
          = Finset.sum (Finset.range n) (fun i ↦ f ((a + i : ℤ) : ℝ)) := h_sum_eq
      _ = Finset.sum (Finset.range n) (fun i ↦ f ((((a - 1 : ℤ) : ℝ)) + (i + 1 : ℕ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [add_assoc, add_left_comm, add_comm, sub_eq_add_neg]
      _ ≤ ∫ t in (((a - 1 : ℤ) : ℝ))..((((a - 1 : ℤ) : ℝ)) + n), f t := by
        exact h_right_window'.sum_le_integral
      _ = ∫ t in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f t := by rw [h_end_left]

/-- For a positive real exponent, the sum of natural-number powers over `Ico K (n + 1)`
dominates the integral of the power function from `K` to `n`. -/
public lemma rpow_sum_Ico_lower_bound
    {δ : ℝ} (hδ : 0 < δ) {K n : ℕ} (hKn : K ≤ n) :
    (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) ≤
      Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ
  have hIntegral :
      ∫ x in (K : ℝ)..(n : ℝ), x ^ δ =
        (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) := by
    rw [_root_.integral_rpow (a := (K : ℝ)) (b := (n : ℝ)) (r := δ) (by left; linarith)]
    ring_nf
  have hIntervalBound :
      ∀ k ∈ Finset.Ico K n,
        ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), x ^ δ ≤ (((k + 1 : ℕ) : ℝ) ^ δ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) := by exact_mod_cast Nat.le_succ k
    have hδ_gt_neg_one : -1 < δ := by
      linarith
    have hfk :
        IntervalIntegrable (fun x : ℝ ↦ x ^ δ) MeasureTheory.volume (k : ℝ) (((k + 1 : ℕ) : ℝ)) := by
      exact intervalIntegral.intervalIntegrable_rpow' (a := (k : ℝ))
        (b := (((k + 1 : ℕ) : ℝ))) hδ_gt_neg_one
    have hgk :
        IntervalIntegrable (fun _ : ℝ ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) MeasureTheory.volume
          (k : ℝ) (((k + 1 : ℕ) : ℝ)) := by
      exact continuous_const.intervalIntegrable _ _
    have hmono :
        ∀ x ∈ Set.Icc (k : ℝ) (((k + 1 : ℕ) : ℝ)), x ^ δ ≤ (((k + 1 : ℕ) : ℝ) ^ δ) := by
      intro x hx
      have hx_nonneg : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx.1
      exact
        (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hδ_nonneg)
          (show x ∈ Set.Ici (0 : ℝ) from hx_nonneg)
          (show (((k + 1 : ℕ) : ℝ)) ∈ Set.Ici (0 : ℝ) from by
            show 0 ≤ (((k + 1 : ℕ) : ℝ))
            positivity)
          hx.2
    calc
      ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), x ^ δ ≤
          ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), (((k + 1 : ℕ) : ℝ) ^ δ) :=
        intervalIntegral.integral_mono_on hk_le hfk hgk hmono
      _ = (((k + 1 : ℕ) : ℝ) ^ δ) := by
        simp [intervalIntegral.integral_const, hk_le]
  have hPartitionLe :
      ∫ x in (K : ℝ)..(n : ℝ), x ^ δ ≤
        Finset.sum (Finset.Ico K n) (fun k ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := fun x : ℝ ↦ x ^ δ) (μ := MeasureTheory.volume) hKn]
    · exact Finset.sum_le_sum hIntervalBound
    · intro k hk
      have hδ_gt_neg_one : -1 < δ := by
        linarith
      exact intervalIntegral.intervalIntegrable_rpow' (a := (k : ℝ))
        (b := (((k + 1 : ℕ) : ℝ))) hδ_gt_neg_one
  have hShift :
      Finset.sum (Finset.Ico K n) (fun k ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) =
        Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hInsert :
      Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) ≤
        Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
    have hKterm_nonneg : 0 ≤ (K : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg K) δ
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hKn) (fun k ↦ (k : ℝ) ^ δ)]
    simpa [add_comm] using (le_add_of_nonneg_left hKterm_nonneg :
      Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) ≤
        (K : ℝ) ^ δ +
          Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ))
  calc
    (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) =
        ∫ x in (K : ℝ)..(n : ℝ), x ^ δ := by
          rw [hIntegral]
    _ ≤ Finset.sum (Finset.Ico K n) (fun k ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) := hPartitionLe
    _ = Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := hShift
    _ ≤ Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := hInsert


open MeasureTheory

namespace AntitoneOn

/-- A nonnegative antitone zero-based sampled tail differs from its
improper integral by at most the zeroth sample. -/
lemma tsum_sub_integral_Ioi_zero_bounds {φ : ℝ → ℝ}
    (hanti : AntitoneOn φ (Set.Ici (0 : ℝ)))
    (hint : IntegrableOn φ (Set.Ioi (0 : ℝ)))
    (hnonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ φ t) :
    0 ≤ (∑' n : ℕ, φ n) - ∫ t in Set.Ioi (0 : ℝ), φ t ∧
      ((∑' n : ℕ, φ n) - ∫ t in Set.Ioi (0 : ℝ), φ t ≤ φ 0) := by
  have hnonnegIoi : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ φ t := fun t ht ↦
    hnonneg t (by simpa [Set.mem_Ici] using ht.le)
  have hsummable : Summable (fun n : ℕ ↦ φ n) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnonnegIoi
  constructor
  · -- The integral-test lower bound gives the nonnegative side of the sandwich.
    exact sub_nonneg.mpr (hanti.integral_le_tsum hsummable hnonnegIoi)
  · -- The converse integral-test bound controls the excess by the first sample.
    have hupper := hanti.tsum_le_integral hint hnonnegIoi
    linarith

end AntitoneOn

namespace Finset

/-- The difference between the shifted and unshifted `range m`
partial sums telescopes to the endpoint defect. -/
private lemma sumRangeShift_sub_sumRange_eq {α : Type*} [AddCommGroup α] (f : ℕ → α) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, f (k + 1)) - ∑ k ∈ Finset.range m, f k = f m - f 0
  | 0 => by
      -- The empty prefix has no interior contribution, so only the endpoints remain.
      simp
  | m + 1 => by
      -- Extend the two range sums by one term, then telescope the interior defect inductively.
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        (∑ k ∈ Finset.range m, f (k + 1)) + f (m + 1) - ((∑ k ∈ Finset.range m, f k) + f m)
            = ((∑ k ∈ Finset.range m, f (k + 1)) - ∑ k ∈ Finset.range m, f k) +
                (f (m + 1) - f m) := by
                  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        _ = (f m - f 0) + (f (m + 1) - f m) := by rw [sumRangeShift_sub_sumRange_eq]
        _ = f (m + 1) - f 0 := by abel_nf

end Finset

end
