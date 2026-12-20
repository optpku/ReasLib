/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.Sequence
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The quadratic recurrence x ↦ x² + x

The starting value changes the behavior of the recurrence
`x (n + 1) = x n ^ 2 + x n`. Starting at zero gives the constant zero
sequence. Starting at one gives terms bounded below by `n + 1`, so the
sequence is unbounded and has no finite limit.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 2.2.
-/

@[expose] public section

/-- The real sequence starting at `x₁` whose successor is the square of the current term plus the current term. -/
def quadraticRecursiveSequence (x₁ : ℝ) : ℕ → ℝ :=
  fun n => Nat.recOn n x₁ (fun _ x_n => x_n ^ 2 + x_n)

/-- The initial term of the quadratic recurrence is its specified initial value. -/
lemma quadraticRecursiveSequence_zero (x₁ : ℝ) :
    quadraticRecursiveSequence x₁ 0 = x₁ := rfl

/-- Each successor term of the quadratic recurrence is the square of the current term plus the current term. -/
lemma quadraticRecursiveSequence_succ (x₁ : ℝ) (n : ℕ) :
    quadraticRecursiveSequence x₁ (n + 1) =
      (quadraticRecursiveSequence x₁ n) ^ 2 + quadraticRecursiveSequence x₁ n := rfl

/-- The quadratic recurrence starting at one is bounded below by the natural successor at every index. -/
lemma quadraticRecursiveSequence_one_lower_bound :
    ∀ n : ℕ, quadraticRecursiveSequence 1 n ≥ (n : ℝ) + 1 := by
  intro n
  induction' n with n ih
  · norm_num [quadraticRecursiveSequence]
  · have hrec :
        quadraticRecursiveSequence 1 (n + 1) =
          quadraticRecursiveSequence 1 n ^ 2 +
            quadraticRecursiveSequence 1 n := by
        simp [quadraticRecursiveSequence]
    have hge_one : (1 : ℝ) ≤ quadraticRecursiveSequence 1 n := by
      linarith [ih]
    have hstep :
        quadraticRecursiveSequence 1 (n + 1) ≥
          quadraticRecursiveSequence 1 n + 1 := by
      have hcalc :
          quadraticRecursiveSequence 1 n ^ 2 +
              quadraticRecursiveSequence 1 n ≥
            quadraticRecursiveSequence 1 n + 1 := by
        nlinarith [hge_one]
      simpa [hrec] using hcalc
    have hbound :
        quadraticRecursiveSequence 1 (n + 1) ≥ (n : ℝ) + 1 + 1 := by
      linarith [hstep, ih]
    simpa [Nat.cast_succ, add_assoc] using hbound

/-- The range of the quadratic recurrence starting at one is unbounded. -/
lemma Real.not_isBounded_range_quadraticRecursiveSequence_one :
    ¬ Bornology.IsBounded (Set.range (quadraticRecursiveSequence 1)) := by
  intro hB
  obtain ⟨B, hB⟩ := (isBounded_iff_forall_norm_le (s := Set.range (quadraticRecursiveSequence 1))).1 hB
  have hB : ∀ n : ℕ, |quadraticRecursiveSequence 1 n| ≤ B :=
    fun n => by simpa only [Real.norm_eq_abs] using hB _ (Set.mem_range_self n)
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hlower := quadraticRecursiveSequence_one_lower_bound N
  have hnonneg : 0 ≤ quadraticRecursiveSequence 1 N := by linarith [hlower]
  have habsle : |quadraticRecursiveSequence 1 N| ≤ B := hB N
  have hle : quadraticRecursiveSequence 1 N ≤ B := by
    have hrewrite :
        |quadraticRecursiveSequence 1 N| =
          quadraticRecursiveSequence 1 N :=
      abs_of_nonneg hnonneg
    simpa [hrewrite] using habsle
  have hB_lt : (B : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : B < quadraticRecursiveSequence 1 N := by
    linarith [hlower, hB_lt]
  linarith

/-- The quadratic recurrence starting at zero is identically zero. -/
lemma quadraticRecursiveSequence_zero_eq_zero :
    ∀ n : ℕ, quadraticRecursiveSequence 0 n = 0 := by
  intro n
  induction' n with n ih
  · simp [quadraticRecursiveSequence]
  · calc
      quadraticRecursiveSequence 0 (n + 1)
          = quadraticRecursiveSequence 0 n ^ 2 +
              quadraticRecursiveSequence 0 n := by
              simp [quadraticRecursiveSequence]
      _ = 0 := by simp [ih]

namespace Real

/-- The quadratic recurrence starting at one has no finite real limit. -/
lemma not_exists_tendsto_quadraticRecursiveSequence_one :
    ¬ ∃ l : ℝ,
      Filter.Tendsto (quadraticRecursiveSequence 1) Filter.atTop (nhds l) := by
  rintro ⟨l, hl⟩
  exact not_isBounded_range_quadraticRecursiveSequence_one
    (Metric.isBounded_range_of_tendsto _ hl)

/-- The quadratic recurrence starting at zero converges to zero. -/
lemma tendsto_quadraticRecursiveSequence_zero :
    Filter.Tendsto (quadraticRecursiveSequence 0) Filter.atTop (nhds (0 : ℝ)) := by
  have hzero : quadraticRecursiveSequence 0 = fun _ : ℕ => (0 : ℝ) := by
    funext n
    exact quadraticRecursiveSequence_zero_eq_zero n
  rw [hzero]
  exact tendsto_const_nhds

end Real

/-- The quadratic recurrence started at one is unbounded in the explicit
sequence sense. -/
lemma quadraticRecursiveSequence_unbounded :
    ¬ BoundedSequence (quadraticRecursiveSequence 1) := by
  intro hB
  rcases hB with ⟨B, hB⟩
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hlower := quadraticRecursiveSequence_one_lower_bound N
  have hnonneg : 0 ≤ quadraticRecursiveSequence 1 N := by linarith [hlower]
  have habsle : |quadraticRecursiveSequence 1 N| ≤ B := hB N
  have hle : quadraticRecursiveSequence 1 N ≤ B := by
    have hrewrite :
        |quadraticRecursiveSequence 1 N| =
          quadraticRecursiveSequence 1 N :=
      abs_of_nonneg hnonneg
    simpa [hrewrite] using habsle
  have hB_lt : (B : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlt : B < quadraticRecursiveSequence 1 N := by
    linarith [hlower, hB_lt]
  linarith

/-- The quadratic recursion started at `1` does not converge. -/
lemma quadraticRecursiveSequence_diverges :
    ¬ ConvergentSequence (quadraticRecursiveSequence 1) := by
  intro hconv
  have hbounded : BoundedSequence (quadraticRecursiveSequence 1) :=
    convergentSequence_bounded hconv
  exact quadraticRecursiveSequence_unbounded hbounded

/-- Starting the quadratic recursion at `0` yields a sequence converging to
`0`. -/
lemma quadraticRecursiveSequence_zero_converges :
    ConvergesTo (quadraticRecursiveSequence 0) 0 := by
  -- rewrite the recursion as the constant zero sequence and apply the constant limit
  have hconst : ConvergesTo (fun _ : ℕ => (0 : ℝ)) 0 :=
    constant_seq_converges (0 : ℝ)
  have hseq : quadraticRecursiveSequence 0 = fun _ : ℕ => (0 : ℝ) := by
    funext n
    exact quadraticRecursiveSequence_zero_eq_zero n
  exact hseq ▸ hconst

