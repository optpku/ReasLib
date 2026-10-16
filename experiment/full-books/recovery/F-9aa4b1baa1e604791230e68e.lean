import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section02_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9aa4b1baa1e604791230e68e




section Chap05
section Section02

/-  Lemma 5.2.5c (Properties of the inner product (c), linearity in the first
variable): for `f, g, h ∈ C(ℝ/ℤ; ℂ)` and `c ∈ ℂ`,
`⟪f + g, h⟫ = ⟪f, h⟫ + ⟪g, h⟫` and `⟪cf, g⟫ = c ⟪f, g⟫`. -/

lemma recovered_0
    (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (c : ℂ) :
    periodicInnerProduct (addPeriodicFunction f g) h =
      periodicInnerProduct f h + periodicInnerProduct g h ∧
      periodicInnerProduct (smulPeriodicFunction c f) g = c * periodicInnerProduct f g := by
  first
  | exact _root_.periodicInnerProduct_linearity_first
  | solve | apply _root_.periodicInnerProduct_linearity_first <;> assumption

#print axioms recovered_0

lemma recovered_1
    (u v : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    star (periodicInnerProduct u v) = periodicInnerProduct v u := by
  first
  | exact _root_.helperForLemma_5_2_5d_star_swap
  | solve | apply _root_.helperForLemma_5_2_5d_star_swap <;> assumption

#print axioms recovered_1

lemma recovered_2
    (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (c : ℂ) :
    periodicInnerProduct f (addPeriodicFunction g h) =
      periodicInnerProduct f g + periodicInnerProduct f h ∧
      periodicInnerProduct f (smulPeriodicFunction c g) = star c * periodicInnerProduct f g := by
  first
  | exact _root_.periodicInnerProduct_antilinearity_second
  | solve | apply _root_.periodicInnerProduct_antilinearity_second <;> assumption

#print axioms recovered_2

noncomputable def recovered_3
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℝ :=
  sSup (Set.range (fun x : Set.Icc (0 : ℝ) 1 => ‖f.1 x‖))

/-  Helper for Exercise 5.2.3: `0` belongs to the fundamental interval `[0,1]`. -/

example : @recovered_3 = @_root_.periodicLInftyNorm := rfl
#print axioms recovered_3

lemma recovered_4 :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.helperForExercise_5_2_3_zero_mem_Icc
  | solve | apply _root_.helperForExercise_5_2_3_zero_mem_Icc <;> assumption

#print axioms recovered_4

lemma recovered_5
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    BddAbove (Set.range (fun x : Set.Icc (0 : ℝ) 1 => ‖f.1 x‖)) := by
  first
  | exact _root_.helperForExercise_5_2_3_lInftyRange_bddAbove
  | solve | apply _root_.helperForExercise_5_2_3_lInftyRange_bddAbove <;> assumption

#print axioms recovered_5

lemma recovered_6
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    Set.Nonempty (Set.range (fun x : Set.Icc (0 : ℝ) 1 => ‖f.1 x‖)) := by
  first
  | exact _root_.helperForExercise_5_2_3_lInftyRange_nonempty
  | solve | apply _root_.helperForExercise_5_2_3_lInftyRange_nonempty <;> assumption

#print axioms recovered_6

lemma recovered_7
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    0 ≤ periodicLInftyNorm f := by
  first
  | exact _root_.helperForExercise_5_2_3_lInfty_nonneg
  | solve | apply _root_.helperForExercise_5_2_3_lInfty_nonneg <;> assumption

#print axioms recovered_7

lemma recovered_8
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Complex.normSq (f.1 x) ≤ periodicLInftyNorm f ^ (2 : ℕ) := by
  first
  | exact _root_.helperForExercise_5_2_3_normSq_le_lInftySq
  | solve | apply _root_.helperForExercise_5_2_3_normSq_le_lInftySq <;> assumption

#print axioms recovered_8

lemma recovered_9
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0) :
    0 < periodicL2Norm f := by
  first
  | exact _root_.helperForExercise_5_2_3_nonzero_implies_l2_pos
  | solve | apply _root_.helperForExercise_5_2_3_nonzero_implies_l2_pos <;> assumption

#print axioms recovered_9

lemma recovered_10
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm f ≤ periodicLInftyNorm f := by
  first
  | exact _root_.helperForExercise_5_2_3_l2_le_lInfty
  | solve | apply _root_.helperForExercise_5_2_3_l2_le_lInfty <;> assumption

#print axioms recovered_10

lemma recovered_11
    (A : ℝ) :
    ‖(A : ℂ)‖ = |A| := by
  first
  | exact _root_.helperForExercise_5_2_3_complexNorm_ofReal
  | solve | apply _root_.helperForExercise_5_2_3_complexNorm_ofReal <;> assumption

#print axioms recovered_11

lemma recovered_12
    (c : ℂ) :
    periodicLInftyNorm (smulPeriodicFunction c expTwoPiIPeriodicFunction) = ‖c‖ := by
  first
  | exact _root_.helperForExercise_5_2_3_lInfty_smul_exp
  | solve | apply _root_.helperForExercise_5_2_3_lInfty_smul_exp <;> assumption

#print axioms recovered_12

lemma recovered_13
    (A : ℝ) (hA : 0 < A) :
    ∃ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      f.1 ≠ 0 ∧ periodicL2Norm f = A ∧ periodicLInftyNorm f = A := by
  first
  | exact _root_.helperForExercise_5_2_3_exists_exact_norms_on_diagonal
  | solve | apply _root_.helperForExercise_5_2_3_exists_exact_norms_on_diagonal <;> assumption

#print axioms recovered_13

lemma recovered_14
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N = r := by
  first
  | exact _root_.helperForExercise_5_2_3_choose_parameters_for_ratio
  | solve | apply _root_.helperForExercise_5_2_3_choose_parameters_for_ratio <;> assumption

#print axioms recovered_14

lemma recovered_15
    (n : ℤ) :
    Continuous (fun x : ℝ => Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) ∧
      Function.Periodic (fun x : ℝ => Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ))) 1 := by
  first
  | exact _root_.continuous_periodic_expMode
  | solve | apply _root_.continuous_periodic_expMode <;> assumption

#print axioms recovered_15

noncomputable def recovered_16
    (n : ℤ) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨fun x : ℝ => Complex.exp (((n : ℂ) * (2 * Real.pi * Complex.I)) * (x : ℂ)),
    continuous_periodic_expMode n⟩

/-  Helper for Exercise 5.2.3: every Fourier mode has unit pointwise magnitude. -/

example : @recovered_16 = @_root_.expModePeriodicFunction := rfl
#print axioms recovered_16

lemma recovered_17
    (n : ℤ) (x : ℝ) :
    ‖(expModePeriodicFunction n).1 x‖ = 1 := by
  first
  | exact _root_.helperForExercise_5_2_3_expMode_norm_eq_one
  | solve | apply _root_.helperForExercise_5_2_3_expMode_norm_eq_one <;> assumption

#print axioms recovered_17

lemma recovered_18
    (m n : ℤ) :
    periodicInnerProduct (expModePeriodicFunction m) (expModePeriodicFunction n) =
      if m = n then (1 : ℂ) else 0 := by
  first
  | exact _root_.helperForExercise_5_2_3_expMode_inner
  | solve | apply _root_.helperForExercise_5_2_3_expMode_inner <;> assumption

#print axioms recovered_18

lemma recovered_19
    (n : ℤ) :
    periodicL2Norm (expModePeriodicFunction n) ^ (2 : ℕ) = (1 : ℝ) := by
  first
  | exact _root_.helperForExercise_5_2_3_expMode_l2Sq_eq_one
  | solve | apply _root_.helperForExercise_5_2_3_expMode_l2Sq_eq_one <;> assumption

#print axioms recovered_19

noncomputable def recovered_20 : ℕ → {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}
  | 0 => smulPeriodicFunction (0 : ℂ) (expModePeriodicFunction 0)
  | N + 1 => addPeriodicFunction (sumExpModes N) (expModePeriodicFunction (N + 1))

/-  Helper for Exercise 5.2.3: `sumExpModes N` is orthogonal to any higher mode. -/

example : @recovered_20 = @_root_.sumExpModes := by
  funext n
  cases n <;> rfl
#print axioms recovered_20

lemma recovered_21
    (N k : ℕ) (hk : N < k) :
    periodicInnerProduct (sumExpModes N) (expModePeriodicFunction k) = 0 := by
  first
  | exact _root_.helperForExercise_5_2_3_sumExpModes_inner_of_lt
  | solve | apply _root_.helperForExercise_5_2_3_sumExpModes_inner_of_lt <;> assumption

#print axioms recovered_21

lemma recovered_22
    (N : ℕ) :
    periodicInnerProduct (sumExpModes N) (expModePeriodicFunction (N + 1)) = 0 := by
  first
  | exact _root_.helperForExercise_5_2_3_sumExpModes_inner_next
  | solve | apply _root_.helperForExercise_5_2_3_sumExpModes_inner_next <;> assumption

#print axioms recovered_22

lemma recovered_23
    (N : ℕ) :
    periodicInnerProduct (expModePeriodicFunction 0) (sumExpModes N) = 0 := by
  first
  | exact _root_.helperForExercise_5_2_3_constMode_inner_sumExpModes
  | solve | apply _root_.helperForExercise_5_2_3_constMode_inner_sumExpModes <;> assumption

#print axioms recovered_23

lemma recovered_24
    (N : ℕ) :
    periodicL2Norm (sumExpModes N) ^ (2 : ℕ) = (N : ℝ) := by
  first
  | exact _root_.helperForExercise_5_2_3_sumExpModes_l2Sq
  | solve | apply _root_.helperForExercise_5_2_3_sumExpModes_l2Sq <;> assumption

#print axioms recovered_24

lemma recovered_25
    (N : ℕ) :
    (sumExpModes N).1 (0 : ℝ) = (N : ℂ) := by
  first
  | exact _root_.helperForExercise_5_2_3_sumExpModes_value_zero
  | solve | apply _root_.helperForExercise_5_2_3_sumExpModes_value_zero <;> assumption

#print axioms recovered_25

lemma recovered_26
    (N : ℕ) (x : ℝ) :
    ‖(sumExpModes N).1 x‖ ≤ (N : ℝ) := by
  first
  | exact _root_.helperForExercise_5_2_3_sumExpModes_norm_le
  | solve | apply _root_.helperForExercise_5_2_3_sumExpModes_norm_le <;> assumption

#print axioms recovered_26

noncomputable def recovered_27
    (N : ℕ) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  smulPeriodicFunction ((1 / (N : ℝ)) : ℂ) (sumExpModes N)

/-  Helper for Exercise 5.2.3: exact profile of the normalized mode average, including
orthogonality to the constant mode, exact `L^2` square, exact `L^∞`, and value at `0`. -/

example : @recovered_27 = @_root_.averageExpModesPeriodicFunction := rfl
#print axioms recovered_27

lemma recovered_28
    (N : ℕ) (hN : 1 ≤ N) :
    ∃ g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      periodicInnerProduct (expModePeriodicFunction 0) g = 0 ∧
      periodicL2Norm g ^ (2 : ℕ) = (1 : ℝ) / N ∧
      periodicLInftyNorm g = 1 ∧ g.1 0 = 1 := by
  first
  | exact _root_.helperForExercise_5_2_3_average_modes_profile
  | solve | apply _root_.helperForExercise_5_2_3_average_modes_profile <;> assumption

#print axioms recovered_28

lemma recovered_29
    (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      periodicLInftyNorm u = 1 ∧
      periodicL2Norm u ^ (2 : ℕ) = t ^ (2 : ℕ) + (1 - t) ^ (2 : ℕ) / N ∧
      u.1 0 = 1 := by
  first
  | exact _root_.helperForExercise_5_2_3_blend_profile
  | solve | apply _root_.helperForExercise_5_2_3_blend_profile <;> assumption

#print axioms recovered_29

lemma recovered_30
    (A B : ℝ) (hA : 0 < A) (hAB : A < B) :
    ∃ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      f.1 ≠ 0 ∧ periodicL2Norm f = A ∧ periodicLInftyNorm f = B := by
  first
  | exact _root_.helperForExercise_5_2_3_exists_exact_norms_strict
  | solve | apply _root_.helperForExercise_5_2_3_exists_exact_norms_strict <;> assumption

#print axioms recovered_30

theorem recovered_31 :
    (∀ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
      f.1 ≠ 0 →
        0 < periodicL2Norm f ∧ periodicL2Norm f ≤ periodicLInftyNorm f) ∧
      (∀ A B : ℝ, 0 < A → A ≤ B →
        ∃ f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1},
          f.1 ≠ 0 ∧ periodicL2Norm f = A ∧ periodicLInftyNorm f = B) := by
  first
  | exact _root_.exercise_5_2_3
  | solve | apply _root_.exercise_5_2_3 <;> assumption

#print axioms recovered_31
end Section02
end Chap05



end Recovery_F_9aa4b1baa1e604791230e68e
