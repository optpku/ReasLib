module

public import ReasLib.Analysis.Order.LiminfLimsup
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

open Filter
open scoped BigOperators Topology

variable {Ω : Type*}

/-- The Cesàro average of the first `n + 1` positive-index terms of a pointwise real sequence. -/
@[expose] noncomputable def Cesaro.average (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc 1 (n + 1), X i ω) / (n + 1 : ℝ)

/-- The positive-index Cesàro average is the sum over `[1, n + 1]` divided by `n + 1`. -/
theorem Cesaro.average_apply (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Cesaro.average X n ω = (∑ i ∈ Finset.Icc 1 (n + 1), X i ω) / (n + 1 : ℝ) := rfl

/-- The Cesàro average obtained by deleting the first `N` summands but
keeping the original denominator `n + 1`. -/
@[expose] noncomputable def Cesaro.tailAverage (X : ℕ → Ω → ℝ) (N n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.Icc (N + 1) (n + 1), X i ω) / (n + 1 : ℝ)

/-- The difference between a Cesàro average and its fixed-prefix truncation tends to zero.
Eventually the difference is the sum of the omitted prefix divided by `n + 1`. -/
theorem Cesaro.tendsto_average_sub_tail (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Tendsto (fun n ↦ Cesaro.average X n ω - Cesaro.tailAverage X N n ω) atTop (nhds 0) := by
  let prefixSum := ∑ i ∈ Finset.Icc 1 N, X i ω
  have h_event :
      (fun n ↦ Cesaro.average X n ω - Cesaro.tailAverage X N n ω) =ᶠ[atTop]
        fun n : ℕ ↦ prefixSum / (n + 1 : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have hsum :
        (∑ i ∈ Finset.Icc 1 N, X i ω) + ∑ i ∈ Finset.Icc (N + 1) (n + 1), X i ω =
          ∑ i ∈ Finset.Icc 1 (n + 1), X i ω := by
      rw [← Finset.Ico_add_one_right_eq_Icc 1 N,
        ← Finset.Ico_add_one_right_eq_Icc (N + 1) (n + 1),
        ← Finset.Ico_add_one_right_eq_Icc 1 (n + 1)]
      exact Finset.sum_Ico_consecutive (fun i ↦ X i ω) (m := 1) (n := N + 1) (k := n + 2)
        (Nat.succ_le_succ (Nat.zero_le N))
        (Nat.le_trans (Nat.succ_le_succ hn) (Nat.le_succ (n + 1)))
    have hden : (n + 1 : ℝ) ≠ 0 := by positivity
    -- Once `n ≥ N`, the sum splits into the fixed prefix and the tail block with the same
    -- denominator.
    change Cesaro.average X n ω - Cesaro.tailAverage X N n ω = prefixSum / (n + 1 : ℝ)
    rw [Cesaro.average_apply, Cesaro.tailAverage]
    field_simp [hden]
    linarith [hsum, show prefixSum = ∑ i ∈ Finset.Icc 1 N, X i ω from rfl]
  have h_prefix_nat :
      Tendsto (fun n : ℕ ↦ prefixSum / (((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat prefixSum).comp (Filter.tendsto_add_atTop_nat 1)
  have h_prefix :
      Tendsto (fun n : ℕ ↦ prefixSum / (n + 1 : ℝ)) atTop (nhds 0) := by
    simpa using h_prefix_nat
  exact h_prefix.congr' h_event.symm

/-- Deleting finitely many summands from the numerator of the Cesàro
averages does not change their `liminf` or `limsup`. -/
theorem Cesaro.extrema_eq_tail (X : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    liminf (fun n ↦ Cesaro.average X n ω) atTop =
      liminf (fun n ↦ Cesaro.tailAverage X N n ω) atTop ∧
    limsup (fun n ↦ Cesaro.average X n ω) atTop =
      limsup (fun n ↦ Cesaro.tailAverage X N n ω) atTop := by
  -- The prefix discrepancy tends to zero, so the previous stability lemma applies.
  exact Real.liminf_limsup_eq_of_sub
    (fun n ↦ Cesaro.average X n ω) (fun n ↦ Cesaro.tailAverage X N n ω)
    (Cesaro.tendsto_average_sub_tail X N ω)
