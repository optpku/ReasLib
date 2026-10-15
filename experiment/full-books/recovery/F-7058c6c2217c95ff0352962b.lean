import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap03.section02
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_7058c6c2217c95ff0352962b



open Filter
open Metric
open scoped Topology Rat

section Chap03
section Section02

/-  Definition 3.2.1. A function `f : S → ℝ` is continuous at a point `c ∈ S`
if for every `ε > 0` there exists `δ > 0` such that whenever `x ∈ S` satisfies
`|x - c| < δ`, then `|f x - f c| < ε`. A function is continuous on `S` if it is
continuous at every point of `S`. -/

def recovered_0 (S : Set ℝ) (f : S → ℝ) (c : S) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : S, |(x : ℝ) - (c : ℝ)| < δ → |f x - f c| < ε

/-  A function `f : S → ℝ` is continuous on `S` when it is continuous at every
point of `S`. -/

example : @recovered_0 = @_root_.continuousAtInSet := rfl
#print axioms recovered_0

def recovered_1 (S : Set ℝ) (f : S → ℝ) : Prop :=
  ∀ c : S, continuousAtInSet S f c

/-  The epsilon-delta continuity at a point agrees with mathlib's notion of
continuity for subtype domains. -/

example : @recovered_1 = @_root_.continuousOnSet := rfl
#print axioms recovered_1

theorem recovered_2 (S : Set ℝ) (f : S → ℝ) (c : S) :
    continuousAtInSet S f c ↔ ContinuousAt f c := by
  first
  | exact _root_.continuousAtInSet_iff
  | solve | apply _root_.continuousAtInSet_iff <;> assumption

#print axioms recovered_2

theorem recovered_3 (S : Set ℝ) (f : S → ℝ) :
    continuousOnSet S f ↔ Continuous f := by
  first
  | exact _root_.continuousOnSet_iff
  | solve | apply _root_.continuousOnSet_iff <;> assumption

#print axioms recovered_3

lemma recovered_4 (S : Set ℝ) (f : S → ℝ) (c : S) :
    (¬ (c : ℝ) ∈ closure (S \ ({(c : ℝ)} : Set ℝ)) →
      ContinuousAt f c) ∧
    ((c : ℝ) ∈ closure (S \ ({(c : ℝ)} : Set ℝ)) →
      (ContinuousAt f c ↔ Filter.Tendsto f (𝓝 c) (𝓝 (f c)))) ∧
    (ContinuousAt f c ↔
      ∀ u : ℕ → S,
        Filter.Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (c : ℝ)) →
          Filter.Tendsto (fun n => f (u n)) atTop (𝓝 (f c))) := by
  first
  | exact _root_.proposition_3_2_2
  | solve | apply _root_.proposition_3_2_2 <;> assumption

#print axioms recovered_4

lemma recovered_5 (x : {x : ℝ // 0 < x}) : (x : ℝ) ≠ 0 := by
  first
  | exact _root_.subtype_pos_ne_zero
  | solve | apply _root_.subtype_pos_ne_zero <;> assumption

#print axioms recovered_5

lemma recovered_6 (c : {x : ℝ // 0 < x}) :
    ContinuousAt (fun x : {x : ℝ // 0 < x} => (x : ℝ)⁻¹) c := by
  first
  | exact _root_.continuousAt_inv_subtype
  | solve | apply _root_.continuousAt_inv_subtype <;> assumption

#print axioms recovered_6

lemma recovered_7 : Continuous fun x : {x : ℝ // 0 < x} => (x : ℝ)⁻¹ := by
  first
  | exact _root_.example_3_2_3
  | solve | apply _root_.example_3_2_3 <;> assumption

#print axioms recovered_7

lemma recovered_8 (p : Polynomial ℝ) :
    Continuous fun x : ℝ => p.eval x := by
  first
  | exact _root_.polynomial_continuous
  | solve | apply _root_.polynomial_continuous <;> assumption

#print axioms recovered_8

lemma recovered_9 {S : Set ℝ} {f g : S → ℝ} {c : S}
    (hf : ContinuousAt f c) (hg : ContinuousAt g c)
    (h0 : ∀ x : S, g x ≠ 0) :
    ContinuousAt (fun x : S => f x + g x) c ∧
      ContinuousAt (fun x : S => f x - g x) c ∧
      ContinuousAt (fun x : S => f x * g x) c ∧
      ContinuousAt (fun x : S => f x / g x) c := by
  first
  | exact _root_.proposition_3_2_5
  | solve | apply _root_.proposition_3_2_5 <;> assumption

#print axioms recovered_9

lemma recovered_10 : Continuous fun x : ℝ => Real.sin x := by
  first
  | exact _root_.sin_is_continuous
  | solve | apply _root_.sin_is_continuous <;> assumption

#print axioms recovered_10

lemma recovered_11 : Continuous fun x : ℝ => Real.cos x := by
  first
  | exact _root_.cos_is_continuous
  | solve | apply _root_.cos_is_continuous <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    Continuous (fun x : ℝ => Real.sin x) ∧
      Continuous (fun x : ℝ => Real.cos x) := by
  first
  | exact _root_.example_3_2_6
  | solve | apply _root_.example_3_2_6 <;> assumption

#print axioms recovered_12

lemma recovered_13 {A B : Set ℝ} {f : B → ℝ} {g : A → B} {c : A}
    (hf : ContinuousAt f (g c)) (hg : ContinuousAt g c) :
    ContinuousAt (fun x : A => f (g x)) c := by
  first
  | exact _root_.comp_continuousAt_helper
  | solve | apply _root_.comp_continuousAt_helper <;> assumption

#print axioms recovered_13

lemma recovered_14 {A B : Set ℝ} {f : B → ℝ} {g : A → B} {c : A}
    (hg : ContinuousAt g c) (hf : ContinuousAt f (g c)) :
    ContinuousAt (fun x : A => f (g x)) c := by
  first
  | exact _root_.composition_continuousAt
  | solve | apply _root_.composition_continuousAt <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    ContinuousOn (fun x : ℝ => (1 : ℝ) / x) (Set.Ioi 0) := by
  first
  | exact _root_.continuousOn_inv_Ioi
  | solve | apply _root_.continuousOn_inv_Ioi <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    ContinuousOn (fun x : ℝ => Real.sin (1 / x)) (Set.Ioi 0) := by
  first
  | exact _root_.continuousOn_sin_inv
  | solve | apply _root_.continuousOn_sin_inv <;> assumption

#print axioms recovered_16

lemma recovered_17 :
    ContinuousOn (fun x : ℝ => (Real.sin (1 / x)) ^ 2) (Set.Ioi 0) := by
  first
  | exact _root_.example_3_2_8
  | solve | apply _root_.example_3_2_8 <;> assumption

#print axioms recovered_17

lemma recovered_18 {S : Set ℝ} {f : S → ℝ} {c : S}
    (h : ∃ u : ℕ → S,
      Filter.Tendsto (fun n => (u n : ℝ)) Filter.atTop (𝓝 (c : ℝ)) ∧
        ¬ Filter.Tendsto (fun n => f (u n)) Filter.atTop (𝓝 (f c))) :
    ¬ ContinuousAt f c := by
  first
  | exact _root_.proposition_3_2_9
  | solve | apply _root_.proposition_3_2_9 <;> assumption

#print axioms recovered_18

lemma recovered_19 (m : ℕ) :
    (-1 : ℝ) ^ (2 * m) = 1 := by
  first
  | exact _root_.neg_one_pow_even_real
  | solve | apply _root_.neg_one_pow_even_real <;> assumption

#print axioms recovered_19

lemma recovered_20 (m : ℕ) :
    (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  first
  | exact _root_.neg_one_pow_odd_real
  | solve | apply _root_.neg_one_pow_odd_real <;> assumption

#print axioms recovered_20

noncomputable def recovered_21 (x : ℝ) : ℝ :=
  if x < 0 then -1 else 1


example : @recovered_21 = @_root_.jumpDiscontinuity := rfl
#print axioms recovered_21

lemma recovered_22 {x : ℝ} (hx : x < 0) :
    jumpDiscontinuity x = -1 := by
  first
  | exact _root_.jumpDiscontinuity_of_neg
  | solve | apply _root_.jumpDiscontinuity_of_neg <;> assumption

#print axioms recovered_22

lemma recovered_23 {x : ℝ} (hx : 0 ≤ x) :
    jumpDiscontinuity x = 1 := by
  first
  | exact _root_.jumpDiscontinuity_of_nonneg
  | solve | apply _root_.jumpDiscontinuity_of_nonneg <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    Tendsto (fun n : ℕ => jumpDiscontinuity (-((n.succ : ℝ)⁻¹)))
      atTop (𝓝 (-1 : ℝ)) := by
  first
  | exact _root_.jumpDiscontinuity_left_sequence
  | solve | apply _root_.jumpDiscontinuity_left_sequence <;> assumption

#print axioms recovered_24

lemma recovered_25 :
    Tendsto (fun n : ℕ => jumpDiscontinuity ((n.succ : ℝ)⁻¹))
      atTop (𝓝 (1 : ℝ)) := by
  first
  | exact _root_.jumpDiscontinuity_right_sequence
  | solve | apply _root_.jumpDiscontinuity_right_sequence <;> assumption

#print axioms recovered_25

lemma recovered_26 :
    ¬ ∃ l : ℝ,
      Tendsto (fun n : ℕ =>
        jumpDiscontinuity (((-1 : ℝ) ^ n) / (n.succ : ℝ))) atTop (𝓝 l) := by
  first
  | exact _root_.jumpDiscontinuity_alternating_sequence_diverges
  | solve | apply _root_.jumpDiscontinuity_alternating_sequence_diverges <;> assumption

#print axioms recovered_26

lemma recovered_27 : ¬ ContinuousAt jumpDiscontinuity 0 := by
  first
  | exact _root_.example_3_2_10
  | solve | apply _root_.example_3_2_10 <;> assumption

#print axioms recovered_27

noncomputable def recovered_28 (x : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ q : ℚ, (q : ℝ) = x then 1 else 0


example : @recovered_28 = @_root_.dirichlet := rfl
#print axioms recovered_28

lemma recovered_29 {x : ℝ}
    (hx : ∃ q : ℚ, (q : ℝ) = x) : dirichlet x = 1 := by
  first
  | exact _root_.dirichlet_value_rational
  | solve | apply _root_.dirichlet_value_rational <;> assumption

#print axioms recovered_29

lemma recovered_30 {x : ℝ}
    (hx : ¬ ∃ q : ℚ, (q : ℝ) = x) : dirichlet x = 0 := by
  first
  | exact _root_.dirichlet_value_irrational
  | solve | apply _root_.dirichlet_value_irrational <;> assumption

#print axioms recovered_30

lemma recovered_31 {c : ℝ}
    (hc : ∃ q : ℚ, (q : ℝ) = c) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 c) ∧ ∀ n, Irrational (u n) := by
  first
  | exact _root_.dirichlet_irrational_seq_at_rational
  | solve | apply _root_.dirichlet_irrational_seq_at_rational <;> assumption

#print axioms recovered_31

lemma recovered_32 {c : ℝ}
    (hc : Irrational c) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝 c) ∧ ∀ n, ∃ q : ℚ, (q : ℝ) = v n := by
  first
  | exact _root_.dirichlet_rational_seq_at_irrational
  | solve | apply _root_.dirichlet_rational_seq_at_irrational <;> assumption

#print axioms recovered_32

lemma recovered_33 (c : ℝ) : ¬ ContinuousAt dirichlet c := by
  first
  | exact _root_.example_3_2_11
  | solve | apply _root_.example_3_2_11 <;> assumption

#print axioms recovered_33

noncomputable def recovered_34 (x : ℝ) : ℝ :=
  by
    classical
    refine if hx : ∃ q : ℚ, (q : ℝ) = x then ?pos else 0
    exact ((Classical.choose hx).den : ℝ)⁻¹


example : @recovered_34 = @_root_.popcorn := rfl
#print axioms recovered_34

lemma recovered_35 (q : ℚ) :
    popcorn (q : ℝ) = (q.den : ℝ)⁻¹ := by
  first
  | exact _root_.popcorn_value_rational
  | solve | apply _root_.popcorn_value_rational <;> assumption

#print axioms recovered_35

lemma recovered_36 {x : ℝ} (hx : Irrational x) :
    popcorn x = 0 := by
  first
  | exact _root_.popcorn_value_irrational
  | solve | apply _root_.popcorn_value_irrational <;> assumption

#print axioms recovered_36

lemma recovered_37 (K : ℕ) :
    {q : ℚ | q ∈ Set.Icc (0 : ℚ) 1 ∧ q.den ≤ K}.Finite := by
  first
  | exact _root_.finite_rat_interval_small_denom
  | solve | apply _root_.finite_rat_interval_small_denom <;> assumption

#print axioms recovered_37

lemma recovered_38 (K : ℕ) :
    {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ q : ℚ, (q : ℝ) = x ∧ q.den ≤ K}.Finite := by
  first
  | exact _root_.finite_small_denom_rationals
  | solve | apply _root_.finite_small_denom_rationals <;> assumption

#print axioms recovered_38

lemma recovered_39 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : ∃ q : ℚ, (q : ℝ) = c) : ¬ ContinuousAt popcorn c := by
  first
  | exact _root_.popcorn_discontinuous_at_rational
  | solve | apply _root_.popcorn_discontinuous_at_rational <;> assumption

#print axioms recovered_39

lemma recovered_40 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hc : Irrational c) : ContinuousAt popcorn c := by
  first
  | exact _root_.popcorn_continuous_at_irrational
  | solve | apply _root_.popcorn_continuous_at_irrational <;> assumption

#print axioms recovered_40

noncomputable def recovered_41 (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0


example : @recovered_41 = @_root_.removableDiscontinuityExample := rfl
#print axioms recovered_41

lemma recovered_42 :
    ¬ ContinuousAt removableDiscontinuityExample 0 := by
  first
  | exact _root_.removableDiscontinuityExample_not_continuous_at_zero
  | solve | apply _root_.removableDiscontinuityExample_not_continuous_at_zero <;> assumption

#print axioms recovered_42

lemma recovered_43 {x : ℝ} (hx : x ≠ 0) :
    ContinuousAt removableDiscontinuityExample x := by
  first
  | exact _root_.removableDiscontinuityExample_continuous_away_zero
  | solve | apply _root_.removableDiscontinuityExample_continuous_away_zero <;> assumption

#print axioms recovered_43

lemma recovered_44 :
    Tendsto removableDiscontinuityExample (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  first
  | exact _root_.removableDiscontinuityExample_limit
  | solve | apply _root_.removableDiscontinuityExample_limit <;> assumption

#print axioms recovered_44

lemma recovered_45 :
    Continuous fun x : {x : ℝ // x = 0} => removableDiscontinuityExample x := by
  first
  | exact _root_.removableDiscontinuityExample_restrict_singleton
  | solve | apply _root_.removableDiscontinuityExample_restrict_singleton <;> assumption

#print axioms recovered_45

lemma recovered_46 :
    ContinuousOn removableDiscontinuityExample ({0}ᶜ : Set ℝ) := by
  first
  | exact _root_.removableDiscontinuityExample_continuous_on_complement
  | solve | apply _root_.removableDiscontinuityExample_continuous_on_complement <;> assumption

#print axioms recovered_46
end Section02
end Chap03



end Recovery_F_7058c6c2217c95ff0352962b
