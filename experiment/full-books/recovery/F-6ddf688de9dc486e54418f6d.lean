import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section07_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6ddf688de9dc486e54418f6d




section Chap03
section Section07

/-  Theorem 3.10: if `f_n : [a,b] → ℝ` are differentiable with continuous derivatives,
the series `∑ ‖f_n'‖∞` (equation (3.u126)) is convergent, and `∑ f_n(x0)` converges for
some `x0 ∈ [a,b]`, then the series `∑ f_n` converges uniformly on `[a,b]` to a differentiable
function `f`, and for all `x ∈ [a,b]` one has equation (3.u127):
`f'(x) = d/dx (∑ f_n(x)) = ∑ f_n'(x)`. -/

theorem recovered_0
    {a b : ℝ} (ha : a ≤ b) (f : ℕ → ℝ → ℝ)
    (h_diff : ∀ n : ℕ, DifferentiableOn ℝ (f (n + 1)) (Set.Icc a b))
    (h_diff_cont :
      ∀ n : ℕ, ContinuousOn (fun x => deriv (f (n + 1)) x) (Set.Icc a b))
    (h_summable :
      Summable
        (fun n : ℕ =>
          supNormOn (Set.Icc a b) (fun x => deriv (f (n + 1)) x)))
    (hx0 : ∃ x0 ∈ Set.Icc a b, Summable (fun n : ℕ => f (n + 1) x0)) :
    ∃ f_lim : ℝ → ℝ,
      DifferentiableOn ℝ f_lim (Set.Icc a b) ∧
        TendstoUniformlyOn
          (fun N x => (Finset.range N).sum (fun n => f (n + 1) x)) f_lim
          Filter.atTop (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b,
          deriv f_lim x = tsum (fun n : ℕ => deriv (f (n + 1)) x) := by
  first
  | exact _root_.uniformLimit_of_summable_deriv_supNorm
  | solve | apply _root_.uniformLimit_of_summable_deriv_supNorm <;> assumption

#print axioms recovered_0

noncomputable def recovered_1 (x : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

/-  Helper for Proposition 3.21: each Weierstrass summand is continuous. -/

example : @recovered_1 = @_root_.weierstrassFunction := rfl
#print axioms recovered_1

lemma recovered_2 (n : ℕ) :
    Continuous
      (fun x : ℝ =>
        ((4 : ℝ) ^ (n + 1))⁻¹ *
          Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)) := by
  first
  | exact _root_.helperForProposition_3_21_termContinuous
  | solve | apply _root_.helperForProposition_3_21_termContinuous <;> assumption

#print axioms recovered_2

lemma recovered_3 (n : ℕ) :
    ((4 : ℝ) ^ (n + 1))⁻¹ = (1 / 4 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.helperForProposition_3_21_coeffRewrite
  | solve | apply _root_.helperForProposition_3_21_coeffRewrite <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) := by
  first
  | exact _root_.helperForProposition_3_21_majorantSummable
  | solve | apply _root_.helperForProposition_3_21_majorantSummable <;> assumption

#print axioms recovered_4

lemma recovered_5 (n : ℕ) (x : ℝ) :
    ‖((4 : ℝ) ^ (n + 1))⁻¹ *
        Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖ ≤
      (1 / 4 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.helperForProposition_3_21_termNormBound
  | solve | apply _root_.helperForProposition_3_21_termNormBound <;> assumption

#print axioms recovered_5

theorem recovered_6 : Continuous weierstrassFunction := by
  first
  | exact _root_.proposition_3_21
  | solve | apply _root_.proposition_3_21 <;> assumption

#print axioms recovered_6

lemma recovered_7 (θ : ℝ) :
    (Real.cos (θ + Real.pi / 2) - Real.cos θ = -(Real.sin θ + Real.cos θ)) ∧
      (Real.cos (θ + 3 * Real.pi / 2) - Real.cos θ = Real.sin θ - Real.cos θ) := by
  first
  | exact _root_.helperForProposition_3_22_cosQuarterTurns
  | solve | apply _root_.helperForProposition_3_22_cosQuarterTurns <;> assumption

#print axioms recovered_7

lemma recovered_8 (θ : ℝ) :
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤ |Real.cos (θ + (j : ℝ) * Real.pi / 2) - Real.cos θ| := by
  first
  | exact _root_.helperForProposition_3_22_phaseChoiceCore
  | solve | apply _root_.helperForProposition_3_22_phaseChoiceCore <;> assumption

#print axioms recovered_8

lemma recovered_9 (x : ℝ) (N : ℕ) :
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤
        |Real.cos ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) + (j : ℝ) * Real.pi / 2) -
            Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)| := by
  first
  | exact _root_.helperForProposition_3_22_phaseChoice
  | solve | apply _root_.helperForProposition_3_22_phaseChoice <;> assumption

#print axioms recovered_9

noncomputable def recovered_10 (x : ℝ) (N : ℕ) : ℕ :=
  Classical.choose (helperForProposition_3_22_phaseChoice x N)

/-  Helper for Proposition 3.22: the chosen phase index lies in `{1,3}`. -/

example : @recovered_10 = @_root_.helperForProposition_3_22_phaseIndex := rfl
#print axioms recovered_10

lemma recovered_11 (x : ℝ) (N : ℕ) :
    helperForProposition_3_22_phaseIndex x N ∈ ({1, 3} : Set ℕ) := by
  first
  | exact _root_.helperForProposition_3_22_phaseIndex_mem
  | solve | apply _root_.helperForProposition_3_22_phaseIndex_mem <;> assumption

#print axioms recovered_11

lemma recovered_12 (x : ℝ) (N : ℕ) :
    1 ≤
      |Real.cos
            ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) +
              (helperForProposition_3_22_phaseIndex x N : ℝ) * Real.pi / 2) -
          Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)| := by
  first
  | exact _root_.helperForProposition_3_22_phaseIndex_largeCosIncrement
  | solve | apply _root_.helperForProposition_3_22_phaseIndex_largeCosIncrement <;> assumption

#print axioms recovered_12

lemma recovered_13 (x : ℝ) (N : ℕ) :
    0 < (helperForProposition_3_22_phaseIndex x N : ℝ) := by
  first
  | exact _root_.helperForProposition_3_22_phaseIndex_pos
  | solve | apply _root_.helperForProposition_3_22_phaseIndex_pos <;> assumption

#print axioms recovered_13

noncomputable def recovered_14 (x : ℝ) (N : ℕ) : ℝ :=
  (helperForProposition_3_22_phaseIndex x N : ℝ) / (2 * (32 : ℝ) ^ (N + 1))

/-  Helper for Proposition 3.22: all chosen scales are positive. -/

example : @recovered_14 = @_root_.helperForProposition_3_22_scale := rfl
#print axioms recovered_14

lemma recovered_15 (x : ℝ) (N : ℕ) :
    0 < helperForProposition_3_22_scale x N := by
  first
  | exact _root_.helperForProposition_3_22_scale_pos
  | solve | apply _root_.helperForProposition_3_22_scale_pos <;> assumption

#print axioms recovered_15

lemma recovered_16 (x : ℝ) (N : ℕ) :
    helperForProposition_3_22_phaseIndex x N = 1 ∨
      helperForProposition_3_22_phaseIndex x N = 3 := by
  first
  | exact _root_.helperForProposition_3_22_phaseIndex_eq_one_or_three
  | solve | apply _root_.helperForProposition_3_22_phaseIndex_eq_one_or_three <;> assumption

#print axioms recovered_16

lemma recovered_17 (x : ℝ) (N : ℕ) :
    (helperForProposition_3_22_phaseIndex x N : ℝ) ≤ 3 := by
  first
  | exact _root_.helperForProposition_3_22_phaseIndex_le_three
  | solve | apply _root_.helperForProposition_3_22_phaseIndex_le_three <;> assumption

#print axioms recovered_17

lemma recovered_18 (x : ℝ) (N : ℕ) :
    helperForProposition_3_22_scale x N ≤ (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)) := by
  first
  | exact _root_.helperForProposition_3_22_scale_le_three_div
  | solve | apply _root_.helperForProposition_3_22_scale_le_three_div <;> assumption

#print axioms recovered_18

lemma recovered_19 :
    Filter.Tendsto (fun N : ℕ => (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)))
      Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_3_22_threeDivPow_tendsto_zero
  | solve | apply _root_.helperForProposition_3_22_threeDivPow_tendsto_zero <;> assumption

#print axioms recovered_19

lemma recovered_20 (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => helperForProposition_3_22_scale x N)
      Filter.atTop (nhds (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_3_22_scale_tendsto_zero
  | solve | apply _root_.helperForProposition_3_22_scale_tendsto_zero <;> assumption

#print axioms recovered_20

lemma recovered_21 (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => helperForProposition_3_22_scale x N)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  first
  | exact _root_.helperForProposition_3_22_scale_tendsto_nhdsWithin_zero
  | solve | apply _root_.helperForProposition_3_22_scale_tendsto_nhdsWithin_zero <;> assumption

#print axioms recovered_21

lemma recovered_22
    {q : ℕ → ℝ} (hbound : ∀ N : ℕ, (8 : ℝ) ^ N ≤ |q N|) (L : ℝ) :
    ¬ Filter.Tendsto q Filter.atTop (nhds L) := by
  first
  | exact _root_.helperForProposition_3_22_notTendsto_of_absLowerBound
  | solve | apply _root_.helperForProposition_3_22_notTendsto_of_absLowerBound <;> assumption

#print axioms recovered_22

noncomputable def recovered_23 (n : ℕ) (x : ℝ) : ℝ :=
  ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

/-  Helper for Proposition 3.22: each Weierstrass term sequence is summable at fixed `x`. -/

example : @recovered_23 = @_root_.helperForProposition_3_22_term := rfl
#print axioms recovered_23

lemma recovered_24 (x : ℝ) :
    Summable (fun n : ℕ => helperForProposition_3_22_term n x) := by
  first
  | exact _root_.helperForProposition_3_22_termSummable
  | solve | apply _root_.helperForProposition_3_22_termSummable <;> assumption

#print axioms recovered_24

lemma recovered_25
    (x : ℝ) (N n : ℕ) (hn : N < n) :
    Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * (x + helperForProposition_3_22_scale x N)) =
      Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x) := by
  first
  | exact _root_.helperForProposition_3_22_tailCosCancellationAtChosenScale
  | solve | apply _root_.helperForProposition_3_22_tailCosCancellationAtChosenScale <;> assumption

#print axioms recovered_25

lemma recovered_26 (N : ℕ) :
    ((4 : ℝ) ^ (N + 1))⁻¹ * ((32 : ℝ) ^ (N + 1)) = (8 : ℝ) ^ (N + 1) := by
  first
  | exact _root_.helperForProposition_3_22_powRatio
  | solve | apply _root_.helperForProposition_3_22_powRatio <;> assumption

#print axioms recovered_26

lemma recovered_27
    (n : ℕ) (x h : ℝ) (hh : 0 < h) :
    |((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)| ≤
      Real.pi * (8 : ℝ) ^ (n + 1) := by
  first
  | exact _root_.helperForProposition_3_22_termDifferenceQuotientBound
  | solve | apply _root_.helperForProposition_3_22_termDifferenceQuotientBound <;> assumption

#print axioms recovered_27

lemma recovered_28 (N : ℕ) :
    (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1)) ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ N := by
  first
  | exact _root_.helperForProposition_3_22_geometricBound
  | solve | apply _root_.helperForProposition_3_22_geometricBound <;> assumption

#print axioms recovered_28

lemma recovered_29 (N j : ℕ) (hjpos : 0 < (j : ℝ)) :
    ((4 : ℝ) ^ (N + 1))⁻¹ / ((j : ℝ) / (2 * (32 : ℝ) ^ (N + 1))) =
      ((16 : ℝ) / j) * (8 : ℝ) ^ N := by
  first
  | exact _root_.helperForProposition_3_22_coeffOverScale
  | solve | apply _root_.helperForProposition_3_22_coeffOverScale <;> assumption

#print axioms recovered_29

lemma recovered_30 (x : ℝ) (N : ℕ) :
    let h := helperForProposition_3_22_scale x N
    ((weierstrassFunction (x + h) - weierstrassFunction x) / h)
      =
      (((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)
        +
        ∑ n ∈ Finset.range N,
          ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)) := by
  first
  | exact _root_.helperForProposition_3_22_differenceQuotientSplitAtScale
  | solve | apply _root_.helperForProposition_3_22_differenceQuotientSplitAtScale <;> assumption

#print axioms recovered_30

lemma recovered_31 (x : ℝ) (N : ℕ) :
    let h := helperForProposition_3_22_scale x N
    ((16 / 3 : ℝ) * (8 : ℝ) ^ N) ≤
      |((helperForProposition_3_22_term N (x + h) - helperForProposition_3_22_term N x) / h)| := by
  first
  | exact _root_.helperForProposition_3_22_dominantTermLowerBoundAtScale
  | solve | apply _root_.helperForProposition_3_22_dominantTermLowerBoundAtScale <;> assumption

#print axioms recovered_31

lemma recovered_32 (x : ℝ) (N : ℕ) :
    let h := helperForProposition_3_22_scale x N
    |∑ n ∈ Finset.range N,
        ((helperForProposition_3_22_term n (x + h) - helperForProposition_3_22_term n x) / h)|
      ≤ (8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N := by
  first
  | exact _root_.helperForProposition_3_22_remainderBoundAtScale
  | solve | apply _root_.helperForProposition_3_22_remainderBoundAtScale <;> assumption

#print axioms recovered_32

lemma recovered_33 (x : ℝ) :
    ∀ N : ℕ,
      (8 : ℝ) ^ N ≤
        |(weierstrassFunction (x + helperForProposition_3_22_scale x N) -
            weierstrassFunction x) /
          helperForProposition_3_22_scale x N| := by
  first
  | exact _root_.helperForProposition_3_22_differenceQuotientLowerBoundAtChosenScale
  | solve | apply _root_.helperForProposition_3_22_differenceQuotientLowerBoundAtChosenScale <;> assumption

#print axioms recovered_33

lemma recovered_34 (x L : ℝ) :
    ¬ Filter.Tendsto
      (fun N : ℕ =>
        (weierstrassFunction (x + helperForProposition_3_22_scale x N) -
            weierstrassFunction x) /
          helperForProposition_3_22_scale x N)
      Filter.atTop (nhds L) := by
  first
  | exact _root_.helperForProposition_3_22_notTendstoAlongChosenScales
  | solve | apply _root_.helperForProposition_3_22_notTendstoAlongChosenScales <;> assumption

#print axioms recovered_34

lemma recovered_35
    (x : ℝ) (hx : DifferentiableAt ℝ weierstrassFunction x) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun N : ℕ =>
          (weierstrassFunction (x + helperForProposition_3_22_scale x N) -
              weierstrassFunction x) /
            helperForProposition_3_22_scale x N)
        Filter.atTop (nhds L) := by
  first
  | exact _root_.helperForProposition_3_22_differentiableAt_imp_tendstoAlongChosenScales
  | solve | apply _root_.helperForProposition_3_22_differentiableAt_imp_tendstoAlongChosenScales <;> assumption

#print axioms recovered_35

theorem recovered_36 :
    ∀ x : ℝ, ¬ DifferentiableAt ℝ weierstrassFunction x := by
  first
  | exact _root_.proposition_3_22
  | solve | apply _root_.proposition_3_22 <;> assumption

#print axioms recovered_36
end Section07
end Chap03



end Recovery_F_6ddf688de9dc486e54418f6d
