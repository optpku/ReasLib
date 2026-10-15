import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section01
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ac3b0532907311266ce33351



open scoped BigOperators
open Metric

section Chap02
section Section01

/-  Definition 2.1.1: A sequence of real numbers is a function `x : ℕ → ℝ`,
whose `n`-th term is denoted `x n` (often written `xₙ`), and also denoted
`{x_n}_{n=1}^{\infty}`. The sequence is bounded if there exists `B : ℝ` with
`|x n| ≤ B` for all `n`. It is bounded below if there is `B` with `B ≤ x n`
for all `n`, and bounded above if there is `B` with `x n ≤ B` for all `n`. -/

abbrev recovered_0 : Type :=
  ℕ → ℝ

/-  A real sequence admitting a uniform bound on absolute values. -/

example : @recovered_0 = @_root_.RealSequence := rfl
#print axioms recovered_0

def recovered_1 (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, |x n| ≤ B

/-  A real sequence with a uniform lower bound. -/

example : @recovered_1 = @_root_.BoundedSequence := rfl
#print axioms recovered_1

def recovered_2 (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, B ≤ x n

/-  A real sequence with a uniform upper bound. -/

example : @recovered_2 = @_root_.BoundedBelowSequence := rfl
#print axioms recovered_2

def recovered_3 (x : RealSequence) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, x n ≤ B

/-  Closed balls at the origin are described by absolute values. -/

example : @recovered_3 = @_root_.BoundedAboveSequence := rfl
#print axioms recovered_3

lemma recovered_4 (x B : ℝ) :
    x ∈ closedBall (0 : ℝ) B ↔ |x| ≤ B := by
  first
  | exact _root_.real_mem_closedBall_0_iff_abs_le
  | solve | apply _root_.real_mem_closedBall_0_iff_abs_le <;> assumption

#print axioms recovered_4

lemma recovered_5 (x : ℕ → ℝ) (B : ℝ) :
    Set.range x ⊆ closedBall (0 : ℝ) B ↔ ∀ n, |x n| ≤ B := by
  first
  | exact _root_.range_subset_closedBall_iff_abs_bound
  | solve | apply _root_.range_subset_closedBall_iff_abs_bound <;> assumption

#print axioms recovered_5

lemma recovered_6 (x : RealSequence) :
    BoundedSequence x ↔ Bornology.IsBounded (Set.range x) := by
  first
  | exact _root_.boundedSequence_iff_isBounded_range
  | solve | apply _root_.boundedSequence_iff_isBounded_range <;> assumption

#print axioms recovered_6

lemma recovered_7 (x : RealSequence) :
    BoundedAboveSequence x ↔ BddAbove (Set.range x) := by
  first
  | exact _root_.boundedAboveSequence_iff_bddAbove_range
  | solve | apply _root_.boundedAboveSequence_iff_bddAbove_range <;> assumption

#print axioms recovered_7

lemma recovered_8 (x : RealSequence) :
    BoundedBelowSequence x ↔ BddBelow (Set.range x) := by
  first
  | exact _root_.boundedBelowSequence_iff_bddBelow_range
  | solve | apply _root_.boundedBelowSequence_iff_bddBelow_range <;> assumption

#print axioms recovered_8

def recovered_9 (x : RealSequence) (l : ℝ) : Prop :=
  ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, |x n - l| < ε

/-  A real sequence is convergent if it admits a (necessarily unique) limit. -/

example : @recovered_9 = @_root_.ConvergesTo := rfl
#print axioms recovered_9

def recovered_10 (x : RealSequence) : Prop :=
  ∃ l : ℝ, ConvergesTo x l

/-  The book's ε–`M` definition of convergence agrees with the standard
`Filter.Tendsto` formulation in mathlib. -/

example : @recovered_10 = @_root_.ConvergentSequence := rfl
#print axioms recovered_10

lemma recovered_11 (x : RealSequence) (l : ℝ) :
    ConvergesTo x l ↔ Filter.Tendsto x Filter.atTop (nhds l) := by
  first
  | exact _root_.convergesTo_iff_tendsto
  | solve | apply _root_.convergesTo_iff_tendsto <;> assumption

#print axioms recovered_11

lemma recovered_12 (a : ℝ) :
    ConvergesTo (fun _ : ℕ => a) a := by
  first
  | exact _root_.constant_seq_converges
  | solve | apply _root_.constant_seq_converges <;> assumption

#print axioms recovered_12

lemma recovered_13 : ConvergesTo (fun _ : ℕ => (1 : ℝ)) 1 := by
  first
  | exact _root_.constant_one_converges
  | solve | apply _root_.constant_one_converges <;> assumption

#print axioms recovered_13

lemma recovered_14 :
    Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) := by
  first
  | exact _root_.tendsto_inv_nat_succ
  | solve | apply _root_.tendsto_inv_nat_succ <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 := by
  first
  | exact _root_.inv_nat_converges_to_zero
  | solve | apply _root_.inv_nat_converges_to_zero <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    ¬ ConvergentSequence (fun n : ℕ => (-1 : ℝ) ^ n) := by
  first
  | exact _root_.alternating_signs_diverges
  | solve | apply _root_.alternating_signs_diverges <;> assumption

#print axioms recovered_16

lemma recovered_17 {x : RealSequence} {l l' : ℝ}
    (h₁ : ConvergesTo x l) (h₂ : ConvergesTo x l') : l = l' := by
  first
  | exact _root_.convergesTo_unique
  | solve | apply _root_.convergesTo_unique <;> assumption

#print axioms recovered_17

lemma recovered_18 {x : RealSequence}
    (hx : ConvergentSequence x) : BoundedSequence x := by
  first
  | exact _root_.convergentSequence_bounded
  | solve | apply _root_.convergentSequence_bounded <;> assumption

#print axioms recovered_18

lemma recovered_19 (n : ℕ) :
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| =
      (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
  first
  | exact _root_.quadratic_fraction_abs_sub_eq
  | solve | apply _root_.quadratic_fraction_abs_sub_eq <;> assumption

#print axioms recovered_19

lemma recovered_20 (n : ℕ) :
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| ≤
      (1 : ℝ) / (n + 1) := by
  first
  | exact _root_.quadratic_fraction_abs_le_inv
  | solve | apply _root_.quadratic_fraction_abs_le_inv <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    ConvergesTo
      (fun n : ℕ =>
        ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) 1 := by
  first
  | exact _root_.quadratic_fraction_converges_to_one
  | solve | apply _root_.quadratic_fraction_converges_to_one <;> assumption

#print axioms recovered_21

def recovered_22 (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≤ x (n + 1)

/-  A real sequence with nonincreasing successive terms. -/

example : @recovered_22 = @_root_.MonotoneIncreasingSequence := rfl
#print axioms recovered_22

def recovered_23 (x : RealSequence) : Prop :=
  ∀ n : ℕ, x n ≥ x (n + 1)

/-  A real sequence that is either increasing or decreasing. -/

example : @recovered_23 = @_root_.MonotoneDecreasingSequence := rfl
#print axioms recovered_23

def recovered_24 (x : RealSequence) : Prop :=
  MonotoneIncreasingSequence x ∨ MonotoneDecreasingSequence x

/-  A bounded monotone increasing real sequence converges to the supremum of
its range. -/

example : @recovered_24 = @_root_.MonotoneSequence := rfl
#print axioms recovered_24

theorem recovered_25 {x : RealSequence}
    (hx : MonotoneIncreasingSequence x) (hB : BoundedSequence x) :
    ConvergesTo x (sSup (Set.range x)) := by
  first
  | exact _root_.monotoneIncreasingSequence_tendsto_sup
  | solve | apply _root_.monotoneIncreasingSequence_tendsto_sup <;> assumption

#print axioms recovered_25

theorem recovered_26 {x : RealSequence}
    (hx : MonotoneDecreasingSequence x) (hB : BoundedSequence x) :
    ConvergesTo x (sInf (Set.range x)) := by
  first
  | exact _root_.monotoneDecreasingSequence_tendsto_inf
  | solve | apply _root_.monotoneDecreasingSequence_tendsto_inf <;> assumption

#print axioms recovered_26

theorem recovered_27 {x : RealSequence}
    (hx : MonotoneSequence x) :
    BoundedSequence x ↔ ConvergentSequence x := by
  first
  | exact _root_.monotone_sequence_bounded_iff_convergent
  | solve | apply _root_.monotone_sequence_bounded_iff_convergent <;> assumption

#print axioms recovered_27

lemma recovered_28 (x : RealSequence) :
    MonotoneIncreasingSequence x ↔ Monotone x := by
  first
  | exact _root_.monotoneIncreasingSequence_iff_monotone
  | solve | apply _root_.monotoneIncreasingSequence_iff_monotone <;> assumption

#print axioms recovered_28

lemma recovered_29 (x : RealSequence) :
    MonotoneDecreasingSequence x ↔ Antitone x := by
  first
  | exact _root_.monotoneDecreasingSequence_iff_antitone
  | solve | apply _root_.monotoneDecreasingSequence_iff_antitone <;> assumption

#print axioms recovered_29

lemma recovered_30 :
    MonotoneDecreasingSequence (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) ∧
      BoundedBelowSequence (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) ∧
        ConvergesTo (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) 0 := by
  first
  | exact _root_.inv_sqrt_sequence_converges
  | solve | apply _root_.inv_sqrt_sequence_converges <;> assumption

#print axioms recovered_30

lemma recovered_31 :
    MonotoneIncreasingSequence
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))) ∧
      ¬ BoundedAboveSequence
        (fun n : ℕ =>
          Finset.sum (Finset.range (n + 1)) (fun k : ℕ => (1 : ℝ) / (k + 1))) := by
  first
  | exact _root_.harmonic_partial_sums_unbounded
  | solve | apply _root_.harmonic_partial_sums_unbounded <;> assumption

#print axioms recovered_31

lemma recovered_32 {S : Set ℝ}
    (hS : S.Nonempty) (hbounded : Bornology.IsBounded S) :
    ∃ x y : RealSequence,
      (∀ n : ℕ, x n ∈ S) ∧ (∀ n : ℕ, y n ∈ S) ∧
        MonotoneIncreasingSequence x ∧ MonotoneDecreasingSequence y ∧
          ConvergesTo x (sSup S) ∧ ConvergesTo y (sInf S) := by
  first
  | exact _root_.exists_monotone_sequences_tendsto_sup_inf
  | solve | apply _root_.exists_monotone_sequences_tendsto_sup_inf <;> assumption

#print axioms recovered_32

def recovered_33 (x : RealSequence) (K : ℕ) : RealSequence :=
  fun n : ℕ => x (n + (K + 1))

/-  A convergent sequence remains convergent after removing finitely many
initial terms; the limit is unchanged. -/

example : @recovered_33 = @_root_.sequenceTail := rfl
#print axioms recovered_33

lemma recovered_34 {x : RealSequence} {l : ℝ} (K : ℕ)
    (hx : ConvergesTo x l) : ConvergesTo (sequenceTail x K) l := by
  first
  | exact _root_.convergesTo_tail_of_converges
  | solve | apply _root_.convergesTo_tail_of_converges <;> assumption

#print axioms recovered_34

lemma recovered_35 {x : RealSequence} {l : ℝ} (K : ℕ)
    (hK : ConvergesTo (sequenceTail x K) l) : ConvergesTo x l := by
  first
  | exact _root_.convergesTo_of_tail_converges
  | solve | apply _root_.convergesTo_of_tail_converges <;> assumption

#print axioms recovered_35

lemma recovered_36 (x : RealSequence) :
    ConvergentSequence x ↔
      ∀ K : ℕ, ConvergentSequence (sequenceTail x K) := by
  first
  | exact _root_.convergentSequence_iff_all_tails_converge
  | solve | apply _root_.convergentSequence_iff_all_tails_converge <;> assumption

#print axioms recovered_36

lemma recovered_37 (x : RealSequence) :
    ConvergentSequence x ↔ ∃ K : ℕ, ConvergentSequence (sequenceTail x K) := by
  first
  | exact _root_.convergentSequence_iff_exists_tail_converges
  | solve | apply _root_.convergentSequence_iff_exists_tail_converges <;> assumption

#print axioms recovered_37

lemma recovered_38 {x : RealSequence} {l l' : ℝ} (K : ℕ)
    (hx : ConvergesTo x l) (hK : ConvergesTo (sequenceTail x K) l') :
    l = l' := by
  first
  | exact _root_.convergesTo_tail_limit_eq
  | solve | apply _root_.convergesTo_tail_limit_eq <;> assumption

#print axioms recovered_38


lemma recovered_40 {x : RealSequence} (s : RealSubsequence x) :
    ∀ i, i ≤ s.indices i := by
  first
  | exact _root_.subsequence_indices_ge_self
  | solve | apply _root_.subsequence_indices_ge_self <;> assumption

#print axioms recovered_40

def RealSubsequence.recovered_41 {x : RealSequence} (s : RealSubsequence x) :
    RealSequence :=
  fun i : ℕ => x (s.indices i)

/-  A real sequence `y` is a subsequence of `x` if it arises by composing `x`
with a strictly increasing index map. -/

example : @RealSubsequence.recovered_41 = @_root_.RealSubsequence.asSequence := rfl
#print axioms RealSubsequence.recovered_41

def recovered_42 (x y : RealSequence) : Prop :=
  ∃ s : RealSubsequence x, y = s.asSequence

/-  Proposition 2.1.17: If a real sequence `{x_n}` converges, then every
strictly increasing subsequence `{x_{n_i}}` also converges, with the same
limit as the original sequence: `lim_{n → ∞} x_n = lim_{i → ∞} x_{n_i}`. -/

example : @recovered_42 = @_root_.IsRealSubsequence := rfl
#print axioms recovered_42

lemma recovered_43 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (s : RealSubsequence x) :
    ConvergesTo (s.asSequence) l := by
  first
  | exact _root_.convergesTo_subsequence
  | solve | apply _root_.convergesTo_subsequence <;> assumption

#print axioms recovered_43

def recovered_44 : RealSequence :=
  fun n : ℕ => if n % 2 = 0 then (1 : ℝ) else 0

/-  The alternating zero–one sequence diverges, even though its even subsequence
converges to `1` and its odd subsequence converges to `0`. -/

example : @recovered_44 = @_root_.alternatingZeroOneSequence := rfl
#print axioms recovered_44

lemma recovered_45 :
    ¬ ConvergentSequence alternatingZeroOneSequence ∧
      ConvergesTo (fun i : ℕ => alternatingZeroOneSequence (2 * i)) 1 ∧
      ConvergesTo (fun i : ℕ => alternatingZeroOneSequence (2 * i + 1)) 0 := by
  first
  | exact _root_.alternatingZeroOne_subsequences_converge
  | solve | apply _root_.alternatingZeroOne_subsequences_converge <;> assumption

#print axioms recovered_45
end Section01
end Chap02



end Recovery_F_ac3b0532907311266ce33351
