/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Real.Sequence
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Newton iteration for the square root of two

Starting at two, `sqrtTwoNewtonSequence` applies the Newton update for
`x^2 - 2`. Its terms are positive, their squares are at least two, and
the sequence is nonincreasing. Passing to the limit in the recurrence
identifies the limit as `√2`. Convergence is stated both with filters and
with the real-sequence predicate.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 2.2.
-/

@[expose] public section

open Filter

/-- Newton iteration for the square root of two, starting at two and subtracting the squared error divided by twice the current term. -/
noncomputable def sqrtTwoNewtonSequence : ℕ → ℝ :=
  fun n =>
    Nat.recOn n (2 : ℝ)
      (fun _ x_n => x_n - (x_n ^ 2 - 2) / (2 * x_n))

/-- The initial term of the Newton iteration for the square root of two is two. -/
lemma sqrtTwoNewtonSequence_zero : sqrtTwoNewtonSequence 0 = 2 := rfl

/-- Each successor term of the Newton iteration subtracts the squared error divided by twice the current term. -/
lemma sqrtTwoNewtonSequence_succ (n : ℕ) :
    sqrtTwoNewtonSequence (n + 1) = sqrtTwoNewtonSequence n -
      ((sqrtTwoNewtonSequence n) ^ 2 - 2) / (2 * sqrtTwoNewtonSequence n) := rfl

/-- Every term of the Newton iteration for the square root of two is positive. -/
lemma sqrtTwoNewtonSequence_pos : ∀ n : ℕ, 0 < sqrtTwoNewtonSequence n := by
  intro n
  induction' n with n ih
  · norm_num [sqrtTwoNewtonSequence]
  · have hrec :
        sqrtTwoNewtonSequence (n + 1) =
          sqrtTwoNewtonSequence n -
            ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
              (2 * sqrtTwoNewtonSequence n) := by
        simp [sqrtTwoNewtonSequence]
    have hden_pos : 0 < 2 * sqrtTwoNewtonSequence n := by
      have hpos := ih
      nlinarith
    have hnum_pos :
        0 < (sqrtTwoNewtonSequence n) ^ 2 + 2 := by nlinarith
    have hrewrite :
        sqrtTwoNewtonSequence (n + 1) =
          ((sqrtTwoNewtonSequence n) ^ 2 + 2) /
            (2 * sqrtTwoNewtonSequence n) := by
      have hne : (2 * sqrtTwoNewtonSequence n) ≠ 0 := by nlinarith
      calc
        sqrtTwoNewtonSequence (n + 1)
            = sqrtTwoNewtonSequence n -
                ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n) := hrec
        _ = ((sqrtTwoNewtonSequence n) ^ 2 + 2) /
              (2 * sqrtTwoNewtonSequence n) := by
              field_simp [hne]
              ring
    have hpos :
        0 <
          ((sqrtTwoNewtonSequence n) ^ 2 + 2) /
            (2 * sqrtTwoNewtonSequence n) :=
      div_pos hnum_pos hden_pos
    simpa [hrewrite]
      using hpos

/-- The square of every term of the Newton iteration for the square root of two is at least two. -/
lemma sqrtTwoNewtonSequence_sq_sub_two_nonneg :
    ∀ n : ℕ, 0 ≤ (sqrtTwoNewtonSequence n) ^ 2 - 2 := by
  intro n
  induction' n with n ih
  · norm_num [sqrtTwoNewtonSequence]
  · have hpos : 0 < sqrtTwoNewtonSequence n :=
      sqrtTwoNewtonSequence_pos n
    have hden_pos : 0 < 4 * (sqrtTwoNewtonSequence n) ^ 2 := by nlinarith
    have hrewrite :
        sqrtTwoNewtonSequence (n + 1) =
          ((sqrtTwoNewtonSequence n) ^ 2 + 2) /
            (2 * sqrtTwoNewtonSequence n) := by
      have hne : (2 * sqrtTwoNewtonSequence n) ≠ 0 := by nlinarith
      calc
        sqrtTwoNewtonSequence (n + 1)
            = sqrtTwoNewtonSequence n -
                ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n) := by
                  simp [sqrtTwoNewtonSequence]
        _ = ((sqrtTwoNewtonSequence n) ^ 2 + 2) /
              (2 * sqrtTwoNewtonSequence n) := by
              field_simp [hne]
              ring
    have hsq :
        (sqrtTwoNewtonSequence (n + 1)) ^ 2 - 2 =
          ((sqrtTwoNewtonSequence n) ^ 2 - 2) ^ 2 /
            (4 * (sqrtTwoNewtonSequence n) ^ 2) := by
      have hne : (4 * (sqrtTwoNewtonSequence n) ^ 2) ≠ 0 := by nlinarith
      calc
        (sqrtTwoNewtonSequence (n + 1)) ^ 2 - 2
            = (((sqrtTwoNewtonSequence n) ^ 2 + 2) /
                (2 * sqrtTwoNewtonSequence n)) ^ 2 - 2 := by
                simp [hrewrite]
        _ = (((sqrtTwoNewtonSequence n) ^ 2 + 2) ^ 2) /
              (4 * (sqrtTwoNewtonSequence n) ^ 2) - 2 := by ring
        _ =
            ((sqrtTwoNewtonSequence n) ^ 2 - 2) ^ 2 /
              (4 * (sqrtTwoNewtonSequence n) ^ 2) := by
              field_simp [hne]
              ring
    have hnum_nonneg :
        0 ≤ ((sqrtTwoNewtonSequence n) ^ 2 - 2) ^ 2 := by nlinarith
    have hfrac_nonneg :
        0 ≤
          ((sqrtTwoNewtonSequence n) ^ 2 - 2) ^ 2 /
            (4 * (sqrtTwoNewtonSequence n) ^ 2) :=
      div_nonneg hnum_nonneg hden_pos.le
    simpa [hsq]
      using hfrac_nonneg

/-- The Newton iteration for the square root of two is antitone. -/
lemma Real.antitone_sqrtTwoNewtonSequence : Antitone sqrtTwoNewtonSequence := by
  apply antitone_nat_of_succ_le
  intro n
  have hpos : 0 < sqrtTwoNewtonSequence n := sqrtTwoNewtonSequence_pos n
  have hnonneg :
      0 ≤ (sqrtTwoNewtonSequence n) ^ 2 - 2 :=
    sqrtTwoNewtonSequence_sq_sub_two_nonneg n
  have hrec :
      sqrtTwoNewtonSequence (n + 1) =
        sqrtTwoNewtonSequence n -
          ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
            (2 * sqrtTwoNewtonSequence n) := by
    simp [sqrtTwoNewtonSequence]
  have hden_pos : 0 < 2 * sqrtTwoNewtonSequence n := by nlinarith
  have hfrac_nonneg :
      0 ≤
        ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
          (2 * sqrtTwoNewtonSequence n) :=
    div_nonneg hnonneg hden_pos.le
  have hle :
      sqrtTwoNewtonSequence (n + 1) ≤ sqrtTwoNewtonSequence n := by
    have := hrec
    linarith
  simpa [Nat.add_comm] using hle

/-- The Newton iteration starting at two tends to the positive square root of two. -/
lemma Real.tendsto_sqrtTwoNewtonSequence :
    Tendsto sqrtTwoNewtonSequence atTop (nhds (Real.sqrt 2)) := by
  have hnonneg : ∀ n, 0 ≤ sqrtTwoNewtonSequence n :=
    fun n => (sqrtTwoNewtonSequence_pos n).le
  have hbelow : BddBelow (Set.range sqrtTwoNewtonSequence) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hnonneg n
  have hne : (Set.range sqrtTwoNewtonSequence).Nonempty := ⟨_, ⟨0, rfl⟩⟩
  let l := sInf (Set.range sqrtTwoNewtonSequence)
  have hl : Tendsto sqrtTwoNewtonSequence atTop (nhds l) :=
    tendsto_atTop_isGLB Real.antitone_sqrtTwoNewtonSequence
      (Real.isGLB_sInf hne hbelow)
  have htail : Tendsto (fun n => sqrtTwoNewtonSequence (n + 1)) atTop (nhds l) :=
    (tendsto_add_atTop_iff_nat 1).2 hl
  have hmul2 : Tendsto
      (fun n => 2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
      atTop (nhds (2 * (l * l))) := by
    simpa [mul_assoc] using (tendsto_const_nhds.mul (hl.mul htail) :
      Tendsto (fun n => (2 : ℝ) *
        (sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1)))
        atTop (nhds (2 * (l * l))))
  have hsq_add : Tendsto
      (fun n => sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n + 2)
      atTop (nhds (l * l + 2)) := (hl.mul hl).add tendsto_const_nhds
  have hrec :
      ∀ n : ℕ,
        2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1) =
          (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
    intro n
    have hne : (2 * sqrtTwoNewtonSequence n) ≠ 0 := by
      have hpos := sqrtTwoNewtonSequence_pos n
      nlinarith
    have hrec' :
        sqrtTwoNewtonSequence (n + 1) =
          sqrtTwoNewtonSequence n -
            ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
              (2 * sqrtTwoNewtonSequence n) := by
      simp [sqrtTwoNewtonSequence]
    calc
      2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1)
          = 2 * sqrtTwoNewtonSequence n *
              (sqrtTwoNewtonSequence n -
                ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n)) := by
                simp [hrec']
      _ = (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
        have hxne : sqrtTwoNewtonSequence n ≠ 0 := by
          intro hx
          apply hne
          nlinarith [hx]
        have hmul_div :
            2 * sqrtTwoNewtonSequence n *
                (((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n)) =
              (sqrtTwoNewtonSequence n) ^ 2 - 2 := by
          field_simp [hxne]
        have hcalc :
            2 * sqrtTwoNewtonSequence n *
                (sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                    (2 * sqrtTwoNewtonSequence n)) =
              (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
          calc
            2 * sqrtTwoNewtonSequence n *
                (sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                    (2 * sqrtTwoNewtonSequence n)) =
                2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n -
                  2 * sqrtTwoNewtonSequence n *
                    (((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                      (2 * sqrtTwoNewtonSequence n)) := by ring
            _ =
                2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) := by
                simpa using hmul_div
            _ = (sqrtTwoNewtonSequence n) ^ 2 + 2 := by ring
        simpa using hcalc
  have hright : Tendsto
      (fun n => 2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
      atTop (nhds (l * l + 2)) := by
    simpa only [hrec, pow_two] using hsq_add
  have hlimit_eq : 2 * (l * l) = l * l + 2 := tendsto_nhds_unique hmul2 hright
  have hsq : l ^ 2 = 2 := by nlinarith
  have hl_nonneg : 0 ≤ l := ge_of_tendsto' hl hnonneg
  have habs : |l| = Real.sqrt 2 := by
    have := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq_eq_abs] using this
  have hfinal : l = Real.sqrt 2 := by simpa [abs_of_nonneg hl_nonneg] using habs
  simpa [hfinal] using hl


/-- The Newton sequence for `√2` is monotone decreasing. -/
lemma sqrtTwoNewtonSequence_monotone :
    MonotoneDecreasingSequence sqrtTwoNewtonSequence := by
  intro n
  have hpos : 0 < sqrtTwoNewtonSequence n := sqrtTwoNewtonSequence_pos n
  have hnonneg :
      0 ≤ (sqrtTwoNewtonSequence n) ^ 2 - 2 :=
    sqrtTwoNewtonSequence_sq_sub_two_nonneg n
  have hrec :
      sqrtTwoNewtonSequence (n + 1) =
        sqrtTwoNewtonSequence n -
          ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
            (2 * sqrtTwoNewtonSequence n) := by
    simp [sqrtTwoNewtonSequence]
  have hden_pos : 0 < 2 * sqrtTwoNewtonSequence n := by nlinarith
  have hfrac_nonneg :
      0 ≤
        ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
          (2 * sqrtTwoNewtonSequence n) :=
    div_nonneg hnonneg hden_pos.le
  have hle :
      sqrtTwoNewtonSequence (n + 1) ≤ sqrtTwoNewtonSequence n := by
    have := hrec
    linarith
  simpa [Nat.add_comm] using hle

/-- The Newton sequence for `√2` converges to `√2`. -/
lemma sqrtTwoNewtonSequence_tendsto :
    ConvergesTo sqrtTwoNewtonSequence (Real.sqrt 2) := by
  classical
  have hmono : MonotoneDecreasingSequence sqrtTwoNewtonSequence :=
    sqrtTwoNewtonSequence_monotone
  have hnonneg : ∀ n, 0 ≤ sqrtTwoNewtonSequence n :=
    fun n => (sqrtTwoNewtonSequence_pos n).le
  have hanti :
      Antitone sqrtTwoNewtonSequence :=
    (monotoneDecreasingSequence_iff_antitone
        sqrtTwoNewtonSequence).1 hmono
  have hbound : BoundedSequence sqrtTwoNewtonSequence := by
    refine ⟨2, ?_⟩
    intro n
    have hle :
        sqrtTwoNewtonSequence n ≤ sqrtTwoNewtonSequence 0 :=
      hanti (Nat.zero_le n)
    have hzero : sqrtTwoNewtonSequence 0 = 2 := by
      simp [sqrtTwoNewtonSequence]
    have hle' : sqrtTwoNewtonSequence n ≤ 2 := by simpa [hzero] using hle
    have hpos' : |sqrtTwoNewtonSequence n| = sqrtTwoNewtonSequence n :=
      abs_of_nonneg (hnonneg n)
    simpa [hpos'] using hle'
  have hmono_seq : MonotoneSequence sqrtTwoNewtonSequence :=
    Or.inr hmono
  have hconv_seq : ConvergentSequence sqrtTwoNewtonSequence :=
    (monotone_sequence_bounded_iff_convergent
        (x := sqrtTwoNewtonSequence) hmono_seq).1 hbound
  rcases hconv_seq with ⟨l, hl⟩
  have htail :
      ConvergesTo (fun n => sqrtTwoNewtonSequence (n + 1)) l := by
    exact convergesTo_tail_of_converges (x := sqrtTwoNewtonSequence) (K := 0) hl
  have hmul :
      ConvergesTo
        (fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (l * l) :=
    limit_mul_of_convergent hl htail
  have hconst2 : ConvergesTo (fun _ : ℕ => (2 : ℝ)) 2 :=
    constant_seq_converges 2
  have hmul2 :
      ConvergesTo
        (fun n =>
          2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (2 * (l * l)) := by
    have :=
      limit_mul_of_convergent (x := fun _ : ℕ => (2 : ℝ))
        (y := fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (l := 2) (m := l * l) hconst2 hmul
    simpa [mul_left_comm, mul_comm, mul_assoc] using this
  have hsq_conv :
      ConvergesTo
        (fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n)
        (l * l) :=
    limit_mul_of_convergent hl hl
  have hsq_add :
      ConvergesTo
        (fun n =>
          sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n + 2)
        (l * l + 2) :=
    limit_add_of_convergent hsq_conv hconst2
  have hrec :
      ∀ n : ℕ,
        2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1) =
          (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
    intro n
    have hne : (2 * sqrtTwoNewtonSequence n) ≠ 0 := by
      have hpos := sqrtTwoNewtonSequence_pos n
      nlinarith
    have hrec' :
        sqrtTwoNewtonSequence (n + 1) =
          sqrtTwoNewtonSequence n -
            ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
              (2 * sqrtTwoNewtonSequence n) := by
      simp [sqrtTwoNewtonSequence]
    calc
      2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1)
          = 2 * sqrtTwoNewtonSequence n *
              (sqrtTwoNewtonSequence n -
                ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n)) := by
                simp [hrec']
      _ = (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
        have hxne : sqrtTwoNewtonSequence n ≠ 0 := by
          intro hx
          apply hne
          nlinarith [hx]
        have hmul_div :
            2 * sqrtTwoNewtonSequence n *
                (((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                  (2 * sqrtTwoNewtonSequence n)) =
              (sqrtTwoNewtonSequence n) ^ 2 - 2 := by
          field_simp [hxne]
        have hcalc :
            2 * sqrtTwoNewtonSequence n *
                (sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                    (2 * sqrtTwoNewtonSequence n)) =
              (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
          calc
            2 * sqrtTwoNewtonSequence n *
                (sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                    (2 * sqrtTwoNewtonSequence n)) =
                2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n -
                  2 * sqrtTwoNewtonSequence n *
                    (((sqrtTwoNewtonSequence n) ^ 2 - 2) /
                      (2 * sqrtTwoNewtonSequence n)) := by ring
            _ =
                2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence n -
                  ((sqrtTwoNewtonSequence n) ^ 2 - 2) := by
                simpa using hmul_div
            _ = (sqrtTwoNewtonSequence n) ^ 2 + 2 := by ring
        simpa using hcalc
  have hsq_add' :
      ConvergesTo
        (fun n => (sqrtTwoNewtonSequence n) ^ 2 + 2)
        (l * l + 2) := by
    simpa [pow_two] using hsq_add
  have hfun_eq :
      (fun n =>
        2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1)) =
        fun n => (sqrtTwoNewtonSequence n) ^ 2 + 2 := by
    funext n
    simpa [pow_two] using hrec n
  have hright :
      ConvergesTo
        (fun n =>
          2 * sqrtTwoNewtonSequence n * sqrtTwoNewtonSequence (n + 1))
        (l * l + 2) := by
    simpa [hfun_eq] using hsq_add'
  have hlimit_eq : 2 * (l * l) = l * l + 2 :=
    convergesTo_unique hmul2 hright
  have hsq : l ^ 2 = 2 := by
    have hsq' : l * l = 2 := by nlinarith
    simpa [pow_two] using hsq'
  have hl_nonneg : 0 ≤ l :=
    limit_le_of_pointwise_le (x := fun _ => (0 : ℝ))
      (y := sqrtTwoNewtonSequence) (l := 0) (m := l)
      (by simpa using (constant_seq_converges (0 : ℝ))) hl
      (by intro n; exact hnonneg n)
  have habs : |l| = Real.sqrt 2 := by
    have := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq_eq_abs] using this
  have hpos_abs : |l| = l := abs_of_nonneg hl_nonneg
  have hfinal : l = Real.sqrt 2 := by
    linarith
  simpa [hfinal] using hl

/-- The Newton sequence for `√2` stays positive, decreases monotonically, and
converges to `√2`. -/
lemma sqrtTwoNewtonSequence_converges :
    (∀ n : ℕ, 0 < sqrtTwoNewtonSequence n) ∧
      MonotoneDecreasingSequence sqrtTwoNewtonSequence ∧
        ConvergesTo sqrtTwoNewtonSequence (Real.sqrt 2) := by
  exact
    ⟨sqrtTwoNewtonSequence_pos, sqrtTwoNewtonSequence_monotone,
      sqrtTwoNewtonSequence_tendsto⟩

