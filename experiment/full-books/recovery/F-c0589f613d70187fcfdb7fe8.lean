import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section02
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section01
import ReasLib.Analysis.Real.Sequence
import ReasLib.Analysis.SpecificLimits.NewtonSqrt
import ReasLib.Analysis.SpecificLimits.QuadraticRecursion
import ReasLib.Analysis.SpecificLimits.Real
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c0589f613d70187fcfdb7fe8




section Chap02
section Section02

                                                                        
                                                                          
                                             
                                                         

lemma recovered_0 {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergesTo x l := by
  first
  | exact _root_.squeeze_converges
  | exact _root_.squeeze_converges (a := a) (b := b) (x := x) (l := l) (hax := hax) (hxb := hxb) (ha := ha) (hb := hb)
  | solve | apply _root_.squeeze_converges <;> assumption
  | solve | symm; apply _root_.squeeze_converges <;> assumption

#print axioms recovered_0
alias «squeeze_converges» := recovered_0

lemma recovered_1 {a b x : RealSequence} {l : ℝ}
    (hax : ∀ n : ℕ, a n ≤ x n) (hxb : ∀ n : ℕ, x n ≤ b n)
    (ha : ConvergesTo a l) (hb : ConvergesTo b l) :
    ConvergentSequence x := by
  first
  | exact _root_.squeeze_convergentSequence
  | exact _root_.squeeze_convergentSequence (a := a) (b := b) (x := x) (l := l) (hax := hax) (hxb := hxb) (ha := ha) (hb := hb)
  | solve | apply _root_.squeeze_convergentSequence <;> assumption
  | solve | symm; apply _root_.squeeze_convergentSequence <;> assumption

#print axioms recovered_1
alias «squeeze_convergentSequence» := recovered_1

lemma recovered_2 :
    ∀ n : ℕ,
      0 ≤ (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ∧
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ≤ (1 : ℝ) / (n + 1) := by
  first
  | exact _root_.Real.inv_mul_sqrt_bounds
  | solve | apply _root_.Real.inv_mul_sqrt_bounds <;> assumption
  | solve | symm; apply _root_.Real.inv_mul_sqrt_bounds <;> assumption

#print axioms recovered_2
alias «inv_mul_sqrt_bounds» := recovered_2

lemma recovered_3 :
    ConvergesTo
      (fun n : ℕ =>
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1))) 0 := by
  refine
    squeeze_converges
      (a := fun _ : ℕ => (0 : ℝ))
      (b := fun n : ℕ => (1 : ℝ) / (n + 1))
      (x :=
        fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1))) (l := 0)
      ?hax ?hxb ?ha ?hb
  · intro n
    exact (inv_mul_sqrt_bounds n).1
  · intro n
    exact (inv_mul_sqrt_bounds n).2
  · simpa using (constant_seq_converges (0 : ℝ))
  · simpa using inv_nat_converges_to_zero
#print axioms recovered_3
alias «inv_mul_sqrt_converges_to_zero» := recovered_3

lemma recovered_4 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m)
    (hxy : ∀ n : ℕ, x n ≤ y n) :
    l ≤ m := by
  first
  | exact _root_.limit_le_of_pointwise_le
  | exact _root_.limit_le_of_pointwise_le (x := x) (y := y) (l := l) (m := m) (hx := hx) (hy := hy) (hxy := hxy)
  | solve | apply _root_.limit_le_of_pointwise_le <;> assumption
  | solve | symm; apply _root_.limit_le_of_pointwise_le <;> assumption

#print axioms recovered_4
alias «limit_le_of_pointwise_le» := recovered_4

lemma recovered_5 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) : 0 ≤ l := by
  have h :=
    limit_le_of_pointwise_le
      (x := fun _ : ℕ => (0 : ℝ))
      (y := x)
      (l := 0)
      (m := l)
      (constant_seq_converges (0 : ℝ))
      hx
      (by
        intro n
        simpa using h_nonneg n)
  simpa using h
#print axioms recovered_5
alias «limit_nonneg_of_pointwise_nonneg» := recovered_5

lemma recovered_6 {x : RealSequence} {a l : ℝ}
    (hx : ConvergesTo x l) (hax : ∀ n : ℕ, a ≤ x n) : a ≤ l := by
  have h :=
    limit_le_of_pointwise_le
      (x := fun _ : ℕ => a)
      (y := x)
      (l := a)
      (m := l)
      (constant_seq_converges a)
      hx
      (by
        intro n
        simpa using hax n)
  simpa using h
#print axioms recovered_6
alias «limit_lower_bound_of_pointwise» := recovered_6

lemma recovered_7 {x : RealSequence} {b l : ℝ}
    (hx : ConvergesTo x l) (hxb : ∀ n : ℕ, x n ≤ b) : l ≤ b := by
  have h :=
    limit_le_of_pointwise_le
      (x := x)
      (y := fun _ : ℕ => b)
      (l := l)
      (m := b)
      hx
      (constant_seq_converges b)
      (by
        intro n
        simpa using hxb n)
  simpa using h
#print axioms recovered_7
alias «limit_upper_bound_of_pointwise» := recovered_7

lemma recovered_8 :
    (∀ {x : RealSequence} {l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, 0 ≤ x n) → 0 ≤ l) ∧
      (∀ {x : RealSequence} {a b l : ℝ},
        ConvergesTo x l → (∀ n : ℕ, a ≤ x n) → (∀ n : ℕ, x n ≤ b) →
          a ≤ l ∧ l ≤ b) := by
  first
  | exact _root_.limit_nonneg_and_between_bounds
  | solve | apply _root_.limit_nonneg_and_between_bounds <;> assumption
  | solve | symm; apply _root_.limit_nonneg_and_between_bounds <;> assumption

#print axioms recovered_8
alias «limit_nonneg_and_between_bounds» := recovered_8

lemma recovered_9 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n + y n) (l + m) := by
  first
  | exact _root_.limit_add_of_convergent
  | exact _root_.limit_add_of_convergent (x := x) (y := y) (l := l) (m := m) (hx := hx) (hy := hy)
  | solve | apply _root_.limit_add_of_convergent <;> assumption
  | solve | symm; apply _root_.limit_add_of_convergent <;> assumption

#print axioms recovered_9
alias «limit_add_of_convergent» := recovered_9

lemma recovered_10 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n - y n) (l - m) := by
  first
  | exact _root_.limit_sub_of_convergent
  | exact _root_.limit_sub_of_convergent (x := x) (y := y) (l := l) (m := m) (hx := hx) (hy := hy)
  | solve | apply _root_.limit_sub_of_convergent <;> assumption
  | solve | symm; apply _root_.limit_sub_of_convergent <;> assumption

#print axioms recovered_10
alias «limit_sub_of_convergent» := recovered_10

lemma recovered_11 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) :
    ConvergesTo (fun n : ℕ => x n * y n) (l * m) := by
  first
  | exact _root_.limit_mul_of_convergent
  | exact _root_.limit_mul_of_convergent (x := x) (y := y) (l := l) (m := m) (hx := hx) (hy := hy)
  | solve | apply _root_.limit_mul_of_convergent <;> assumption
  | solve | symm; apply _root_.limit_mul_of_convergent <;> assumption

#print axioms recovered_11
alias «limit_mul_of_convergent» := recovered_11

lemma recovered_12 {x y : RealSequence} {l m : ℝ}
    (hx : ConvergesTo x l) (hy : ConvergesTo y m) (hm : m ≠ 0)
    (hy_ne_zero : ∀ n : ℕ, y n ≠ 0) :
    ConvergesTo (fun n : ℕ => x n / y n) (l / m) := by
  first
  | exact _root_.limit_div_of_convergent
  | exact _root_.limit_div_of_convergent (x := x) (y := y) (l := l) (m := m) (hx := hx) (hy := hy) (hm := hm) (hy_ne_zero := hy_ne_zero)
  | solve | apply _root_.limit_div_of_convergent <;> assumption
  | solve | symm; apply _root_.limit_div_of_convergent <;> assumption

#print axioms recovered_12
alias «limit_div_of_convergent» := recovered_12

lemma recovered_13 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) (h_nonneg : ∀ n : ℕ, 0 ≤ x n) :
    ConvergesTo (fun n : ℕ => Real.sqrt (x n)) (Real.sqrt l) := by
  first
  | exact _root_.limit_sqrt_of_nonneg
  | exact _root_.limit_sqrt_of_nonneg (x := x) (l := l) (hx := hx) (h_nonneg := h_nonneg)
  | solve | apply _root_.limit_sqrt_of_nonneg <;> assumption
  | solve | symm; apply _root_.limit_sqrt_of_nonneg <;> assumption

#print axioms recovered_13
alias «limit_sqrt_of_nonneg» := recovered_13

lemma recovered_14 {x : RealSequence} {l : ℝ}
    (hx : ConvergesTo x l) :
    ConvergesTo (fun n : ℕ => |x n|) |l| := by
  intro ε hε
  obtain ⟨N, hN⟩ := hx ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have hineq : abs (abs (x n) - abs l) ≤ abs (x n - l) :=
    abs_abs_sub_abs_le_abs_sub (x n) l
  exact lt_of_le_of_lt hineq (hN n hn)
#print axioms recovered_14
alias «limit_abs_of_convergent» := recovered_14

lemma recovered_15 {x : RealSequence}
    (hx : ConvergentSequence x) :
    ConvergentSequence (fun n : ℕ => |x n|) := by
  first
  | exact _root_.abs_convergentSequence
  | exact _root_.abs_convergentSequence (x := x) (hx := hx)
  | solve | apply _root_.abs_convergentSequence <;> assumption
  | solve | symm; apply _root_.abs_convergentSequence <;> assumption

#print axioms recovered_15
alias «abs_convergentSequence» := recovered_15

noncomputable def recovered_16 : RealSequence :=
  fun n =>
    Nat.recOn n (2 : ℝ)
      (fun _ x_n => x_n - (x_n ^ 2 - 2) / (2 * x_n))

                                                                             
                   

example : @recovered_16 = (by first | exact @_root_.sqrtTwoNewtonSequence | (apply _root_.sqrtTwoNewtonSequence <;> assumption) | (intros; apply _root_.sqrtTwoNewtonSequence <;> assumption)) := rfl
#print axioms recovered_16
noncomputable abbrev sqrtTwoNewtonSequence : RealSequence :=
  fun n =>
    Nat.recOn n (2 : ℝ)
      (fun _ x_n => x_n - (x_n ^ 2 - 2) / (2 * x_n))

                                                                             
                   

lemma recovered_17 : ∀ n : ℕ, 0 < sqrtTwoNewtonSequence n := by
  first
  | exact _root_.sqrtTwoNewtonSequence_pos
  | solve | apply _root_.sqrtTwoNewtonSequence_pos <;> assumption
  | solve | symm; apply _root_.sqrtTwoNewtonSequence_pos <;> assumption

#print axioms recovered_17
alias «sqrtTwoNewtonSequence_pos» := recovered_17

lemma recovered_18 :
    ∀ n : ℕ, 0 ≤ (sqrtTwoNewtonSequence n) ^ 2 - 2 := by
  first
  | exact _root_.sqrtTwoNewtonSequence_sq_sub_two_nonneg
  | solve | apply _root_.sqrtTwoNewtonSequence_sq_sub_two_nonneg <;> assumption
  | solve | symm; apply _root_.sqrtTwoNewtonSequence_sq_sub_two_nonneg <;> assumption

#print axioms recovered_18
alias «sqrtTwoNewtonSequence_sq_sub_two_nonneg» := recovered_18

lemma recovered_19 :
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
#print axioms recovered_19
alias «sqrtTwoNewtonSequence_monotone» := recovered_19

lemma recovered_20 :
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
    simpa [sequenceTail] using
      (convergesTo_tail_of_converges (x := sqrtTwoNewtonSequence) (K := 0) hl)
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
#print axioms recovered_20
alias «sqrtTwoNewtonSequence_tendsto» := recovered_20

lemma recovered_21 :
    (∀ n : ℕ, 0 < sqrtTwoNewtonSequence n) ∧
      MonotoneDecreasingSequence sqrtTwoNewtonSequence ∧
        ConvergesTo sqrtTwoNewtonSequence (Real.sqrt 2) := by
  first
  | exact _root_.sqrtTwoNewtonSequence_converges
  | solve | apply _root_.sqrtTwoNewtonSequence_converges <;> assumption
  | solve | symm; apply _root_.sqrtTwoNewtonSequence_converges <;> assumption

#print axioms recovered_21
alias «sqrtTwoNewtonSequence_converges» := recovered_21

def recovered_22 (x₁ : ℝ) : RealSequence :=
  fun n => Nat.recOn n x₁ (fun _ x_n => x_n ^ 2 + x_n)

                                                              

example : @recovered_22 = (by first | exact @_root_.quadraticRecursiveSequence | (apply _root_.quadraticRecursiveSequence <;> assumption) | (intros; apply _root_.quadraticRecursiveSequence <;> assumption)) := rfl
#print axioms recovered_22
abbrev quadraticRecursiveSequence (x₁ : ℝ) : RealSequence :=
  fun n => Nat.recOn n x₁ (fun _ x_n => x_n ^ 2 + x_n)

                                                              

lemma recovered_23 :
    ∀ n : ℕ, quadraticRecursiveSequence 1 n ≥ (n : ℝ) + 1 := by
  first
  | exact _root_.quadraticRecursiveSequence_one_lower_bound
  | solve | apply _root_.quadraticRecursiveSequence_one_lower_bound <;> assumption
  | solve | symm; apply _root_.quadraticRecursiveSequence_one_lower_bound <;> assumption

#print axioms recovered_23
alias «quadraticRecursiveSequence_one_lower_bound» := recovered_23

lemma recovered_24 :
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
#print axioms recovered_24
alias «quadraticRecursiveSequence_unbounded» := recovered_24

lemma recovered_25 :
    ¬ ConvergentSequence (quadraticRecursiveSequence 1) := by
  intro hconv
  have hbounded : BoundedSequence (quadraticRecursiveSequence 1) :=
    convergentSequence_bounded hconv
  exact quadraticRecursiveSequence_unbounded hbounded
#print axioms recovered_25
alias «quadraticRecursiveSequence_diverges» := recovered_25

lemma recovered_26 :
    ∀ n : ℕ, quadraticRecursiveSequence 0 n = 0 := by
  first
  | exact _root_.quadraticRecursiveSequence_zero_eq_zero
  | solve | apply _root_.quadraticRecursiveSequence_zero_eq_zero <;> assumption
  | solve | symm; apply _root_.quadraticRecursiveSequence_zero_eq_zero <;> assumption

#print axioms recovered_26
alias «quadraticRecursiveSequence_zero_eq_zero» := recovered_26

lemma recovered_27 :
    ConvergesTo (quadraticRecursiveSequence 0) 0 := by
                                                                                     
  have hconst : ConvergesTo (fun _ : ℕ => (0 : ℝ)) 0 :=
    constant_seq_converges (0 : ℝ)
  have hseq : quadraticRecursiveSequence 0 = fun _ : ℕ => (0 : ℝ) := by
    funext n
    exact quadraticRecursiveSequence_zero_eq_zero n
  exact hseq ▸ hconst
#print axioms recovered_27
alias «quadraticRecursiveSequence_zero_converges» := recovered_27

lemma recovered_28 {x a : RealSequence} {x₀ : ℝ}
    (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergesTo x x₀ := by
  first
  | exact _root_.converges_of_abs_sub_le_converging_to_zero
  | exact _root_.converges_of_abs_sub_le_converging_to_zero (x := x) (a := a) (x₀ := x₀) (ha := ha) (hbound := hbound)
  | solve | apply _root_.converges_of_abs_sub_le_converging_to_zero <;> assumption
  | solve | symm; apply _root_.converges_of_abs_sub_le_converging_to_zero <;> assumption

#print axioms recovered_28
alias «converges_of_abs_sub_le_converging_to_zero» := recovered_28

lemma recovered_29 {x a : RealSequence}
    {x₀ : ℝ} (ha : ConvergesTo a 0) (hbound : ∀ n : ℕ, |x n - x₀| ≤ a n) :
    ConvergentSequence x := by
  first
  | exact _root_.convergentSequence_of_abs_sub_le_converging_to_zero
  | exact _root_.convergentSequence_of_abs_sub_le_converging_to_zero (x := x) (a := a) (x₀ := x₀) (ha := ha) (hbound := hbound)
  | solve | apply _root_.convergentSequence_of_abs_sub_le_converging_to_zero <;> assumption
  | solve | symm; apply _root_.convergentSequence_of_abs_sub_le_converging_to_zero <;> assumption

#print axioms recovered_29
alias «convergentSequence_of_abs_sub_le_converging_to_zero» := recovered_29

lemma recovered_30 {c : ℝ} (hc_pos : 0 < c) :
    (c < 1 → ConvergesTo (fun n : ℕ => c ^ n) 0) ∧
      (1 < c → ¬ BoundedSequence (fun n : ℕ => c ^ n)) := by
  first
  | exact _root_.pow_sequence_converges_or_unbounded
  | exact _root_.pow_sequence_converges_or_unbounded (c := c) (hc_pos := hc_pos)
  | solve | apply _root_.pow_sequence_converges_or_unbounded <;> assumption
  | solve | symm; apply _root_.pow_sequence_converges_or_unbounded <;> assumption

#print axioms recovered_30
alias «pow_sequence_converges_or_unbounded» := recovered_30

lemma recovered_31 {x : RealSequence} {L : ℝ}
    (hx_ne : ∀ n : ℕ, x n ≠ 0)
    (hL : ConvergesTo (fun n : ℕ => |x (n + 1)| / |x n|) L) :
    (L < 1 → ConvergesTo x 0) ∧ (1 < L → ¬ BoundedSequence x) := by
  have hx_abs_pos : ∀ n : ℕ, 0 < |x n| := fun n => abs_pos.mpr (hx_ne n)
  have hL_nonneg : 0 ≤ L := by
    by_contra hneg
    have hpos : 0 < -L / 2 := by linarith
    rcases hL (-L / 2) hpos with ⟨N, hN⟩
    have h_nonneg : 0 ≤ |x (N + 1)| / |x N| := by
      have hden_pos : 0 < |x N| := hx_abs_pos N
      have hnum_nonneg : 0 ≤ |x (N + 1)| := abs_nonneg _
      exact div_nonneg hnum_nonneg hden_pos.le
    have hbound := hN N (le_rfl)
    have hlt : |x (N + 1)| / |x N| < L / 2 := by
      have hlt' := (abs_lt.mp hbound).2
      linarith
    have hpos' : 0 < L / 2 := lt_of_le_of_lt h_nonneg hlt
    linarith
  constructor
  · intro hLt
                                  
    set r : ℝ := (L + 1) / 2
    have hL_lt_r : L < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hLt, hrdef]
    have hr_lt_one : r < 1 := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hLt, hrdef]
    have hr_pos : 0 < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hL_nonneg, hrdef]
                                         
    rcases hL (r - L) (sub_pos.mpr hL_lt_r) with ⟨M, hM⟩
    have hratio_le : ∀ n ≥ M, |x (n + 1)| ≤ r * |x n| := by
      intro n hn
      have hbound := hM n hn
      have hlt : |x (n + 1)| / |x n| < r := by
        have hlt' := (abs_lt.mp hbound).2
        linarith
      have hden_pos : 0 < |x n| := hx_abs_pos n
      have hlt_mul : |x (n + 1)| < r * |x n| := by
        have hmul := (mul_lt_mul_of_pos_right hlt hden_pos)
        have hrewrite :
            |x (n + 1)| / |x n| * |x n| = |x (n + 1)| := by
          have hne : |x n| ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
        simpa [hrewrite, mul_comm, mul_left_comm, mul_assoc] using hmul
      exact le_of_lt hlt_mul
                                                 
    have hbound_tail :
        ∀ k : ℕ, |x (M + 1 + k)| ≤ |x (M + 1)| * r ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have hge : M ≤ M + 1 + k := by linarith
          have hstep := hratio_le (M + 1 + k) hge
          have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hmul_le :
              r * |x (M + 1 + k)| ≤ r * (|x (M + 1)| * r ^ k) :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          calc
            |x (M + 1 + k.succ)| = |x (M + 1 + k + 1)| := by
              simp [Nat.succ_eq_add_one, add_comm, add_left_comm]
            _ ≤ r * |x (M + 1 + k)| := by
              simpa [Nat.add_assoc] using hstep
            _ ≤ r * (|x (M + 1)| * r ^ k) := hmul_le
            _ = |x (M + 1)| * r ^ k * r := by ring_nf
            _ = |x (M + 1)| * r ^ k.succ := by
              simp [pow_succ, mul_comm, mul_left_comm]
                                               
    have hpow_conv :
        ConvergesTo (fun k : ℕ => r ^ k) 0 :=
      (pow_sequence_converges_or_unbounded (c := r) hr_pos).1 hr_lt_one
    have hconst := constant_seq_converges (|x (M + 1)|)
    have hupper :
        ConvergesTo (fun k : ℕ => |x (M + 1)| * r ^ k) 0 := by
      have hmul := limit_mul_of_convergent hconst hpow_conv
      simpa [mul_zero] using hmul
                                              
    have htail_abs :
        ConvergesTo (fun k : ℕ => |x (M + 1 + k)|) 0 := by
      refine
        squeeze_converges (a := fun _ => 0)
          (b := fun k => |x (M + 1)| * r ^ k)
          (x := fun k => |x (M + 1 + k)|) (l := 0) ?_ ?_ ?_ ?_
      · intro k
        exact abs_nonneg _
      · intro k
        exact hbound_tail k
      · simpa using (constant_seq_converges (0 : ℝ))
      · simpa using hupper
                                              
    have htail : ConvergesTo (sequenceTail x M) 0 := by
      intro ε hε
      rcases htail_abs ε hε with ⟨N, hN⟩
      refine ⟨N, ?_⟩
      intro n hn
      have h := hN n hn
      have h' : |x (n + (M + 1))| < ε := by
        simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using h
      simpa [sequenceTail, sub_eq_add_neg] using h'
    exact convergesTo_of_tail_converges M htail
  · intro hgt
                                  
    set r : ℝ := (L + 1) / 2
    have hr_gt_one : 1 < r := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_lt_L : r < L := by
      have hrdef : r = (L + 1) / 2 := rfl
      nlinarith [hgt, hrdef]
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt_one
    rcases hL (L - r) (sub_pos.mpr hr_lt_L) with ⟨M, hM⟩
    have hratio_ge : ∀ n ≥ M, |x (n + 1)| ≥ r * |x n| := by
      intro n hn
      have hbound := hM n hn
      have hgt_ratio : r < |x (n + 1)| / |x n| := by
        have hlt' := (abs_lt.mp hbound).1
        linarith
      have hden_pos : 0 < |x n| := hx_abs_pos n
      have hgt_mul : r * |x n| < |x (n + 1)| := by
        have hmul := (mul_lt_mul_of_pos_right hgt_ratio hden_pos)
        have hrewrite :
            |x (n + 1)| / |x n| * |x n| = |x (n + 1)| := by
          have hne : |x n| ≠ 0 := ne_of_gt hden_pos
          field_simp [hne]
        have hcomm :
            r * |x n| = |x n| * r := by ring
                                             
        have hmul' :
            |x n| * r < |x (n + 1)| := by
          have := hmul
          simpa [hrewrite, hcomm, mul_comm, mul_left_comm, mul_assoc] using this
        simpa [hcomm, mul_comm] using hmul'
      exact le_of_lt hgt_mul
                                        
    have hbound_tail :
        ∀ k : ℕ, |x (M + 1 + k)| ≥ |x (M + 1)| * r ^ k := by
      intro k
      induction k with
      | zero =>
          simp
      | succ k ih =>
          have hge : M ≤ M + 1 + k := by linarith
          have hstep : r * |x (M + 1 + k)| ≤ |x (M + 1 + k.succ)| := by
            have h := hratio_ge (M + 1 + k) hge
            simpa [Nat.add_assoc] using h
          have hr_nonneg : 0 ≤ r := le_of_lt hr_pos
          have hmul :
              r * (|x (M + 1)| * r ^ k) ≤ r * |x (M + 1 + k)| :=
            mul_le_mul_of_nonneg_left ih hr_nonneg
          calc
            |x (M + 1)| * r ^ k.succ =
                r * (|x (M + 1)| * r ^ k) := by
                  simp [pow_succ, mul_comm, mul_left_comm]
            _ ≤ r * |x (M + 1 + k)| := hmul
            _ ≤ |x (M + 1 + k.succ)| := hstep
                                                                   
    have hpow_unbounded :
        ¬ BoundedSequence (fun k : ℕ => r ^ k) :=
      (pow_sequence_converges_or_unbounded (c := r) hr_pos).2 hr_gt_one
    intro hbounded
    rcases hbounded with ⟨B, hB⟩
    have hpow_bounded : BoundedSequence (fun k : ℕ => r ^ k) := by
      refine ⟨B / |x (M + 1)|, ?_⟩
      intro k
      have h_upper : |x (M + 1 + k)| ≤ B := hB (M + 1 + k)
      have h_lower : |x (M + 1)| * r ^ k ≤ |x (M + 1 + k)| :=
        hbound_tail k
      have hCpos : 0 < |x (M + 1)| := hx_abs_pos (M + 1)
      have hcomp : |x (M + 1)| * r ^ k ≤ B := le_trans h_lower h_upper
      have hpow_le : r ^ k ≤ B / |x (M + 1)| := by
        have hmul : |x (M + 1)| * r ^ k ≤ B := hcomp
        have hmul' :
            |x (M + 1)| * r ^ k * (|x (M + 1)|)⁻¹ ≤ B * (|x (M + 1)|)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hCpos.le)
        have hne : |x (M + 1)| ≠ 0 := ne_of_gt hCpos
        have hleft :
            |x (M + 1)| * r ^ k * (|x (M + 1)|)⁻¹ = r ^ k := by
          field_simp [mul_comm, mul_left_comm, mul_assoc, hne]
        have hright :
            B * (|x (M + 1)|)⁻¹ = B / |x (M + 1)| := by
          simp [div_eq_mul_inv]
        have : r ^ k ≤ B / |x (M + 1)| := by
          simpa [hleft, hright, mul_comm, mul_left_comm, mul_assoc] using hmul'
        exact this
      have hpow_nonneg : 0 ≤ r ^ k := pow_nonneg (le_of_lt hr_pos) _
      have hpow_abs : |r ^ k| ≤ B / |x (M + 1)| := by
        have habs : |r ^ k| = r ^ k := abs_of_nonneg hpow_nonneg
        simpa [habs] using hpow_le
      simpa using hpow_abs
    exact hpow_unbounded hpow_bounded
#print axioms recovered_31
alias «ratio_test_for_sequences» := recovered_31

lemma recovered_32 :
    ∀ n : ℕ, (2 : ℝ) ^ n / (Nat.factorial n) ≠ 0 := by
  first
  | exact _root_.Real.pow_two_over_factorial_nonzero
  | solve | apply _root_.Real.pow_two_over_factorial_nonzero <;> assumption
  | solve | symm; apply _root_.Real.pow_two_over_factorial_nonzero <;> assumption

#print axioms recovered_32
alias «pow_two_over_factorial_nonzero» := recovered_32

lemma recovered_33 :
    ConvergesTo
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) 0 := by
  have hpos : ∀ n : ℕ, 0 < (2 : ℝ) ^ n / (Nat.factorial n) := by
    intro n
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hfact : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    exact div_pos hpow hfact
  have hratio :
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) =
        fun n : ℕ => (2 : ℝ) / (n + 1) := by
    funext n
    have hposn : 0 < (2 : ℝ) ^ n / (Nat.factorial n) := hpos n
    have hposn1 : 0 < (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      hpos (n + 1)
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    have hfact_succ_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have hsucc_ne : (n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hpos_abs :
        |(2 : ℝ) ^ n / (Nat.factorial n)| =
          (2 : ℝ) ^ n / (Nat.factorial n) := abs_of_pos hposn
    have hpos_abs1 :
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| =
          (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      abs_of_pos hposn1
    calc
      |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|
          =
            ((2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))) /
              ((2 : ℝ) ^ n / (Nat.factorial n)) := by
                simp [hpos_abs, hpos_abs1]
      _ = (2 : ℝ) / (n + 1) := by
        field_simp [pow_succ, Nat.factorial_succ, hpow_ne, hfact_ne,
          hfact_succ_ne, hsucc_ne]
        simp [Nat.factorial_succ]
        ring
  have hlim_inv : ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 :=
    inv_nat_converges_to_zero
  have hconst : ConvergesTo (fun _ : ℕ => (2 : ℝ)) 2 :=
    constant_seq_converges 2
  have hlim :
      ConvergesTo (fun n : ℕ => (2 : ℝ) / (n + 1)) 0 := by
    have hmul := limit_mul_of_convergent hconst hlim_inv
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  exact hratio ▸ hlim
#print axioms recovered_33
alias «pow_two_over_factorial_ratio_limit» := recovered_33

lemma recovered_34 :
    ConvergesTo (fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n)) 0 := by
  have hx_ne := pow_two_over_factorial_nonzero
  have hratio := pow_two_over_factorial_ratio_limit
  have htest :=
      (ratio_test_for_sequences
          (x := fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n))
          (L := 0) hx_ne hratio).1
  have hconv := htest (by norm_num)
  simpa using hconv
#print axioms recovered_34
alias «pow_two_over_factorial_converges_to_zero» := recovered_34

lemma recovered_35 :
    ConvergesTo (fun n : ℕ => ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ))) 1 := by
  first
  | exact _root_.nth_root_sequence_converges_to_one
  | solve | apply _root_.nth_root_sequence_converges_to_one <;> assumption
  | solve | symm; apply _root_.nth_root_sequence_converges_to_one <;> assumption

#print axioms recovered_35
alias «nth_root_sequence_converges_to_one» := recovered_35
end Section02
end Chap02



end Recovery_F_c0589f613d70187fcfdb7fe8
