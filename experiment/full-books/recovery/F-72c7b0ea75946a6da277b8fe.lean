import Lean
import Mathlib
import Analysis2_Tao_2022.Chap05.section02_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_72c7b0ea75946a6da277b8fe



section Chap05
section Section02

/-  Definition 5.2.1 (Inner product): for `f, g ∈ C(ℝ/ℤ;ℂ)` (modeled as continuous,
`ℤ`-periodic functions `ℝ → ℂ`), define
`⟪f, g⟫ = ∫ x in [0,1], f x * conj (g x) dx`. -/

noncomputable def recovered_0
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℂ :=
  ∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)

/-  Orthogonality for continuous, `1`-periodic complex-valued functions. -/

example : @recovered_0 = @_root_.periodicInnerProduct := rfl
#print axioms recovered_0

def recovered_1
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : Prop :=
  periodicInnerProduct f g = 0

/-  The `L^2` metric on continuous, `1`-periodic complex-valued functions. -/

example : @recovered_1 = @_root_.periodicOrthogonal := rfl
#print axioms recovered_1

noncomputable def recovered_2
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℝ :=
  Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x - g.1 x‖ ^ (2 : ℕ))

/-  Definition 5.2.2 (Orthogonality and the `L^2` metric): for
`f, g ∈ C(ℝ/ℤ;ℂ)` (modeled as continuous, `1`-periodic functions `ℝ → ℂ`),
(i) `f` and `g` are orthogonal iff `⟪f, g⟫ = 0`; and
(ii) `d_{L^2}(f,g) = (∫_[0,1] ‖f(x) - g(x)‖^2 dx)^(1/2)`. -/

example : @recovered_2 = @_root_.periodicL2Metric := rfl
#print axioms recovered_2

noncomputable def recovered_3 :
    ({h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} →
      {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} → Prop) ×
    ({h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} →
      {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} → ℝ) :=
  (periodicOrthogonal, periodicL2Metric)

/-  Definition 5.2.3 (`L^2`-convergence): for a sequence `(f_n)` in
`C(ℝ/ℤ;ℂ)` and `f ∈ C(ℝ/ℤ;ℂ)`, `(f_n)` converges to `f` in `L^2` when
`d_{L^2}(f_n, f) → 0` as `n → ∞`. -/

example : @recovered_3 = @_root_.periodicOrthogonalityAndL2Metric := rfl
#print axioms recovered_3

def recovered_4
    (fSeq : ℕ → {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : Prop :=
  Filter.Tendsto (fun n => periodicL2Metric (fSeq n) f) Filter.atTop (nhds (0 : ℝ))

/-  The constant function `x ↦ 1` is continuous and `1`-periodic. -/

example : @recovered_4 = @_root_.periodicL2ConvergesTo := rfl
#print axioms recovered_4

lemma recovered_5 :
    Continuous (fun _ : ℝ => (1 : ℂ)) ∧ Function.Periodic (fun _ : ℝ => (1 : ℂ)) 1 := by
  first
  | exact _root_.continuous_periodic_constOne
  | solve | apply _root_.continuous_periodic_constOne <;> assumption

#print axioms recovered_5

lemma recovered_6 :
    Continuous (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x)) ∧
      Function.Periodic (fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x)) 1 := by
  first
  | exact _root_.continuous_periodic_expTwoPiI
  | solve | apply _root_.continuous_periodic_expTwoPiI <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨fun _ : ℝ => (1 : ℂ), continuous_periodic_constOne⟩

/-  The `1`-periodic function induced by `x ↦ exp(2πix)`. -/

example : @recovered_7 = @_root_.constOnePeriodicFunction := rfl
#print axioms recovered_7

noncomputable def recovered_8 :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨fun x : ℝ => Complex.exp (2 * Real.pi * Complex.I * x), continuous_periodic_expTwoPiI⟩

/-  Helper for Example 5.2.3: rewrite the integrand as an exponential with negative coefficient. -/

example : @recovered_8 = @_root_.expTwoPiIPeriodicFunction := rfl
#print axioms recovered_8

lemma recovered_9 (x : ℝ) :
    (1 : ℂ) * star (Complex.exp (2 * Real.pi * Complex.I * x)) =
      Complex.exp ((-(2 * Real.pi * Complex.I)) * x) := by
  first
  | exact _root_.helperForExample_5_2_3_integrand_rewrite
  | solve | apply _root_.helperForExample_5_2_3_integrand_rewrite <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    ((-(2 * Real.pi * Complex.I)) : ℂ) ≠ 0 := by
  first
  | exact _root_.helperForExample_5_2_3_coeff_ne_zero
  | solve | apply _root_.helperForExample_5_2_3_coeff_ne_zero <;> assumption

#print axioms recovered_10

lemma recovered_11 :
    Complex.exp (-(2 * Real.pi * Complex.I)) = 1 := by
  first
  | exact _root_.helperForExample_5_2_3_exp_neg_twoPiI_eq_one
  | solve | apply _root_.helperForExample_5_2_3_exp_neg_twoPiI_eq_one <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    ∫ x in Set.Icc (0 : ℝ) 1, Complex.exp ((-(2 * Real.pi * Complex.I)) * x) = 0 := by
  first
  | exact _root_.helperForExample_5_2_3_interval_integral_exp_neg_twoPiI
  | solve | apply _root_.helperForExample_5_2_3_interval_integral_exp_neg_twoPiI <;> assumption

#print axioms recovered_12

theorem recovered_13 :
    periodicInnerProduct constOnePeriodicFunction expTwoPiIPeriodicFunction = 0 := by
  first
  | exact _root_.periodicInnerProduct_constOne_expTwoPiI
  | solve | apply _root_.periodicInnerProduct_constOne_expTwoPiI <;> assumption

#print axioms recovered_13

noncomputable def recovered_14
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) : ℝ :=
  Real.sqrt (periodicInnerProduct f f).re

/-  Helper for Example 5.2.6: the self-inner-product integrand is identically `1`. -/

example : @recovered_14 = @_root_.periodicL2Norm := rfl
#print axioms recovered_14

lemma recovered_15 (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * x) *
        star (Complex.exp (2 * Real.pi * Complex.I * x)) = (1 : ℂ) := by
  first
  | exact _root_.helperForExample_5_2_6_pointwise_selfInner_integrand_eq_one
  | solve | apply _root_.helperForExample_5_2_6_pointwise_selfInner_integrand_eq_one <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    periodicInnerProduct expTwoPiIPeriodicFunction expTwoPiIPeriodicFunction = (1 : ℂ) := by
  first
  | exact _root_.helperForExample_5_2_6_innerProduct_self_eq_one
  | solve | apply _root_.helperForExample_5_2_6_innerProduct_self_eq_one <;> assumption

#print axioms recovered_16

lemma recovered_17 :
    (periodicInnerProduct expTwoPiIPeriodicFunction expTwoPiIPeriodicFunction).re = 1 := by
  first
  | exact _root_.helperForExample_5_2_6_realpart_selfInner_eq_one
  | solve | apply _root_.helperForExample_5_2_6_realpart_selfInner_eq_one <;> assumption

#print axioms recovered_17

theorem recovered_18 :
    periodicL2Norm expTwoPiIPeriodicFunction = 1 := by
  first
  | exact _root_.expTwoPiIPeriodicFunction_l2Norm_eq_one
  | solve | apply _root_.expTwoPiIPeriodicFunction_l2Norm_eq_one <;> assumption

#print axioms recovered_18

lemma recovered_19
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f f).re = ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x) := by
  first
  | exact _root_.helperForLemma_5_2_7a_re_eq_intervalIntegral_normSq
  | solve | apply _root_.helperForLemma_5_2_7a_re_eq_intervalIntegral_normSq <;> assumption

#print axioms recovered_19

lemma recovered_20
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0 := by
  first
  | exact _root_.helperForLemma_5_2_7a_exists_nonzero_in_unit_interval
  | solve | apply _root_.helperForLemma_5_2_7a_exists_nonzero_in_unit_interval <;> assumption

#print axioms recovered_20

lemma recovered_21
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0) :
    0 < (periodicInnerProduct f f).re := by
  first
  | exact _root_.helperForLemma_5_2_7a_re_pos_of_nonzero
  | solve | apply _root_.helperForLemma_5_2_7a_re_pos_of_nonzero <;> assumption

#print axioms recovered_21

lemma recovered_22
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f f).re = 0 ↔ f.1 = 0 := by
  first
  | exact _root_.helperForLemma_5_2_7a_re_eq_zero_iff_fun_zero
  | solve | apply _root_.helperForLemma_5_2_7a_re_eq_zero_iff_fun_zero <;> assumption

#print axioms recovered_22

lemma recovered_23
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm f = 0 ↔ (periodicInnerProduct f f).re = 0 := by
  first
  | exact _root_.helperForLemma_5_2_7a_l2_eq_zero_iff_re_eq_zero
  | solve | apply _root_.helperForLemma_5_2_7a_l2_eq_zero_iff_re_eq_zero <;> assumption

#print axioms recovered_23

lemma recovered_24
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm f = 0 ↔ f.1 = 0 := by
  first
  | exact _root_.periodicL2Norm_eq_zero_iff
  | solve | apply _root_.periodicL2Norm_eq_zero_iff <;> assumption

#print axioms recovered_24

lemma recovered_25
    (u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    MeasureTheory.MemLp (fun x => u.1 x) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  first
  | exact _root_.helperForLemma_5_2_7b_memLp_two_restrict_Icc
  | solve | apply _root_.helperForLemma_5_2_7b_memLp_two_restrict_Icc <;> assumption

#print axioms recovered_25

lemma recovered_26
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    ‖f.1 x * star (g.1 x)‖ = ‖f.1 x‖ * ‖g.1 x‖ := by
  first
  | exact _root_.helperForLemma_5_2_7b_pointwise_norm_mul_star
  | solve | apply _root_.helperForLemma_5_2_7b_pointwise_norm_mul_star <;> assumption

#print axioms recovered_26

lemma recovered_27
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    ∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ * ‖g.1 x‖
      ≤ (∫ x in Set.Icc (0 : ℝ) 1, ‖f.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          * (∫ x in Set.Icc (0 : ℝ) 1, ‖g.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  first
  | exact _root_.helperForLemma_5_2_7b_holder_norm_on_Icc
  | solve | apply _root_.helperForLemma_5_2_7b_holder_norm_on_Icc <;> assumption

#print axioms recovered_27

lemma recovered_28
    (u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖u.1 x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = periodicL2Norm u := by
  first
  | exact _root_.helperForLemma_5_2_7b_rhs_factor_eq_periodicL2Norm
  | solve | apply _root_.helperForLemma_5_2_7b_rhs_factor_eq_periodicL2Norm <;> assumption

#print axioms recovered_28

lemma recovered_29
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    ‖periodicInnerProduct f g‖ ≤ periodicL2Norm f * periodicL2Norm g := by
  first
  | exact _root_.periodicInnerProduct_abs_le_periodicL2Norm_mul
  | solve | apply _root_.periodicInnerProduct_abs_le_periodicL2Norm_mul <;> assumption

#print axioms recovered_29

lemma recovered_30
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    g.1 x * star (f.1 x) = star (f.1 x * star (g.1 x)) := by
  first
  | exact _root_.helperForLemma_5_2_5a_pointwise_swap_to_conj
  | solve | apply _root_.helperForLemma_5_2_5a_pointwise_swap_to_conj <;> assumption

#print axioms recovered_30

lemma recovered_31
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (∫ x in Set.Icc (0 : ℝ) 1, star (f.1 x * star (g.1 x))) =
      star (∫ x in Set.Icc (0 : ℝ) 1, f.1 x * star (g.1 x)) := by
  first
  | exact _root_.helperForLemma_5_2_5a_conj_of_setIntegral_Icc
  | solve | apply _root_.helperForLemma_5_2_5a_conj_of_setIntegral_Icc <;> assumption

#print axioms recovered_31

lemma recovered_32
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct g f = star (periodicInnerProduct f g) := by
  first
  | exact _root_.periodicInnerProduct_hermitian
  | solve | apply _root_.periodicInnerProduct_hermitian <;> assumption

#print axioms recovered_32

lemma recovered_33
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct f f =
      ∫ x in Set.Icc (0 : ℝ) 1, ((Complex.normSq (f.1 x) : ℝ) : ℂ) := by
  first
  | exact _root_.helperForLemma_5_2_5b_self_eq_setIntegral_normSq
  | solve | apply _root_.helperForLemma_5_2_5b_self_eq_setIntegral_normSq <;> assumption

#print axioms recovered_33

lemma recovered_34
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f f).re = ∫ x in (0 : ℝ)..1, Complex.normSq (f.1 x) := by
  first
  | exact _root_.helperForLemma_5_2_5b_re_eq_intervalIntegral_normSq
  | solve | apply _root_.helperForLemma_5_2_5b_re_eq_intervalIntegral_normSq <;> assumption

#print axioms recovered_34

lemma recovered_35
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hne : f.1 ≠ 0) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0 := by
  first
  | exact _root_.helperForLemma_5_2_5b_exists_nonzero_in_unit_interval
  | solve | apply _root_.helperForLemma_5_2_5b_exists_nonzero_in_unit_interval <;> assumption

#print axioms recovered_35

lemma recovered_36
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hExists : ∃ x ∈ Set.Icc (0 : ℝ) 1, f.1 x ≠ 0) :
    0 < (periodicInnerProduct f f).re := by
  first
  | exact _root_.helperForLemma_5_2_5b_re_pos_of_exists_nonzero_in_unit_interval
  | solve | apply _root_.helperForLemma_5_2_5b_re_pos_of_exists_nonzero_in_unit_interval <;> assumption

#print axioms recovered_36

lemma recovered_37
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f f).im = 0 := by
  first
  | exact _root_.helperForLemma_5_2_5b_self_im_eq_zero
  | solve | apply _root_.helperForLemma_5_2_5b_self_im_eq_zero <;> assumption

#print axioms recovered_37

lemma recovered_38
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (0 : ℝ) ≤ (periodicInnerProduct f f).re ∧
      (periodicInnerProduct f f).im = 0 ∧
      (periodicInnerProduct f f = 0 ↔ f.1 = 0) := by
  first
  | exact _root_.periodicInnerProduct_positivity
  | solve | apply _root_.periodicInnerProduct_positivity <;> assumption

#print axioms recovered_38

lemma recovered_39
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    Continuous (f.1 + g.1) ∧ Function.Periodic (f.1 + g.1) 1 := by
  first
  | exact _root_.continuous_periodic_add
  | solve | apply _root_.continuous_periodic_add <;> assumption

#print axioms recovered_39

lemma recovered_40
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    Continuous (c • f.1) ∧ Function.Periodic (c • f.1) 1 := by
  first
  | exact _root_.continuous_periodic_smul
  | solve | apply _root_.continuous_periodic_smul <;> assumption

#print axioms recovered_40

noncomputable def recovered_41
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨f.1 + g.1, continuous_periodic_add f g⟩

/-  Scalar multiplication in `C(ℝ/ℤ; ℂ)` modeled as continuous, `1`-periodic functions
`ℝ → ℂ`. -/

example : @recovered_41 = @_root_.addPeriodicFunction := rfl
#print axioms recovered_41

noncomputable def recovered_42
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1} :=
  ⟨c • f.1, continuous_periodic_smul c f⟩

/-  Helper for Lemma 5.2.7c: pointwise expansion of
`(f + g) * conj (f + g)`. -/

example : @recovered_42 = @_root_.smulPeriodicFunction := rfl
#print axioms recovered_42

lemma recovered_43
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    ((f.1 + g.1) x) * star ((f.1 + g.1) x) =
      f.1 x * star (f.1 x) + f.1 x * star (g.1 x) + g.1 x * star (f.1 x) +
        g.1 x * star (g.1 x) := by
  first
  | exact _root_.helperForLemma_5_2_7c_pointwise_add_self_integrand_expand
  | solve | apply _root_.helperForLemma_5_2_7c_pointwise_add_self_integrand_expand <;> assumption

#print axioms recovered_43

lemma recovered_44
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g) =
      periodicInnerProduct f f + periodicInnerProduct f g +
        periodicInnerProduct g f + periodicInnerProduct g g := by
  first
  | exact _root_.helperForLemma_5_2_7c_inner_add_self_expand
  | solve | apply _root_.helperForLemma_5_2_7c_inner_add_self_expand <;> assumption

#print axioms recovered_44

lemma recovered_45
    (u : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct u u).re = periodicL2Norm u ^ (2 : ℕ) := by
  first
  | exact _root_.helperForLemma_5_2_7c_re_self_eq_sq_l2Norm
  | solve | apply _root_.helperForLemma_5_2_7c_re_self_eq_sq_l2Norm <;> assumption

#print axioms recovered_45

lemma recovered_46
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct f g).re + (periodicInnerProduct g f).re ≤
      2 * (periodicL2Norm f * periodicL2Norm g) := by
  first
  | exact _root_.helperForLemma_5_2_7c_cross_re_sum_le_two_mul
  | solve | apply _root_.helperForLemma_5_2_7c_cross_re_sum_le_two_mul <;> assumption

#print axioms recovered_46

lemma recovered_47
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re ≤
      (periodicL2Norm f + periodicL2Norm g) ^ (2 : ℕ) := by
  first
  | exact _root_.helperForLemma_5_2_7c_re_addSelf_le_sq_sum
  | solve | apply _root_.helperForLemma_5_2_7c_re_addSelf_le_sq_sum <;> assumption

#print axioms recovered_47

lemma recovered_48
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm (addPeriodicFunction f g) ≤ periodicL2Norm f + periodicL2Norm g := by
  first
  | exact _root_.periodicL2Norm_add_le
  | solve | apply _root_.periodicL2Norm_add_le <;> assumption

#print axioms recovered_48

lemma recovered_49
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    periodicInnerProduct g f = 0 := by
  first
  | exact _root_.helperForLemma_5_2_7d_swap_inner_eq_zero_of_orthogonal
  | solve | apply _root_.helperForLemma_5_2_7d_swap_inner_eq_zero_of_orthogonal <;> assumption

#print axioms recovered_49

lemma recovered_50
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    (periodicInnerProduct f g).re + (periodicInnerProduct g f).re = 0 := by
  first
  | exact _root_.helperForLemma_5_2_7d_cross_re_sum_eq_zero_of_orthogonal
  | solve | apply _root_.helperForLemma_5_2_7d_cross_re_sum_eq_zero_of_orthogonal <;> assumption

#print axioms recovered_50

lemma recovered_51
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    (periodicInnerProduct (addPeriodicFunction f g) (addPeriodicFunction f g)).re =
      periodicL2Norm f ^ (2 : ℕ) + periodicL2Norm g ^ (2 : ℕ) := by
  first
  | exact _root_.helperForLemma_5_2_7d_re_addSelf_eq_sq_sum_of_orthogonal
  | solve | apply _root_.helperForLemma_5_2_7d_re_addSelf_eq_sq_sum_of_orthogonal <;> assumption

#print axioms recovered_51

lemma recovered_52
    (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1})
    (hfg : periodicInnerProduct f g = 0) :
    periodicL2Norm (addPeriodicFunction f g) ^ (2 : ℕ) =
      periodicL2Norm f ^ (2 : ℕ) + periodicL2Norm g ^ (2 : ℕ) := by
  first
  | exact _root_.periodicL2Norm_pythagoras
  | solve | apply _root_.periodicL2Norm_pythagoras <;> assumption

#print axioms recovered_52

lemma recovered_53
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    Complex.normSq ((smulPeriodicFunction c f).1 x) =
      (‖c‖ ^ (2 : ℕ)) * Complex.normSq (f.1 x) := by
  first
  | exact _root_.helperForLemma_5_2_7e_pointwise_normSq_smul
  | solve | apply _root_.helperForLemma_5_2_7e_pointwise_normSq_smul <;> assumption

#print axioms recovered_53

lemma recovered_54
    (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    0 ≤ (periodicInnerProduct f f).re := by
  first
  | exact _root_.helperForLemma_5_2_7e_re_self_nonneg
  | solve | apply _root_.helperForLemma_5_2_7e_re_self_nonneg <;> assumption

#print axioms recovered_54

lemma recovered_55
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    (periodicInnerProduct (smulPeriodicFunction c f) (smulPeriodicFunction c f)).re =
      (‖c‖ ^ (2 : ℕ)) * (periodicInnerProduct f f).re := by
  first
  | exact _root_.helperForLemma_5_2_7e_re_inner_self_smul
  | solve | apply _root_.helperForLemma_5_2_7e_re_inner_self_smul <;> assumption

#print axioms recovered_55

lemma recovered_56
    (c : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt ((‖c‖ ^ (2 : ℕ)) * t) = ‖c‖ * Real.sqrt t := by
  first
  | exact _root_.helperForLemma_5_2_7e_sqrt_mul_sq_norm
  | solve | apply _root_.helperForLemma_5_2_7e_sqrt_mul_sq_norm <;> assumption

#print axioms recovered_56

lemma recovered_57
    (c : ℂ) (f : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    periodicL2Norm (smulPeriodicFunction c f) = ‖c‖ * periodicL2Norm f := by
  first
  | exact _root_.periodicL2Norm_smul
  | solve | apply _root_.periodicL2Norm_smul <;> assumption

#print axioms recovered_57

lemma recovered_58
    (u v : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) :
    MeasureTheory.IntegrableOn (fun x : ℝ => u.1 x * star (v.1 x)) (Set.Icc (0 : ℝ) 1) := by
  first
  | exact _root_.helperForLemma_5_2_5c_integrableOn_mul_star
  | solve | apply _root_.helperForLemma_5_2_5c_integrableOn_mul_star <;> assumption

#print axioms recovered_58

lemma recovered_59
    (f g h : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    ((f.1 + g.1) x) * star (h.1 x) =
      f.1 x * star (h.1 x) + g.1 x * star (h.1 x) := by
  first
  | exact _root_.helperForLemma_5_2_5c_addIntegrand_expand
  | solve | apply _root_.helperForLemma_5_2_5c_addIntegrand_expand <;> assumption

#print axioms recovered_59

lemma recovered_60
    (c : ℂ) (f g : {h : ℝ → ℂ // Continuous h ∧ Function.Periodic h 1}) (x : ℝ) :
    (c • f.1) x * star (g.1 x) = c * (f.1 x * star (g.1 x)) := by
  first
  | exact _root_.helperForLemma_5_2_5c_smulIntegrand_factor
  | solve | apply _root_.helperForLemma_5_2_5c_smulIntegrand_factor <;> assumption

#print axioms recovered_60
end Section02
end Chap05



end Recovery_F_72c7b0ea75946a6da277b8fe
