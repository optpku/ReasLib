import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section07_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fd9f55ed20bb70922a224335



section Chap04
section Section07

/-  Definition 4.7.1 (Trigonometric functions): for each `z : ℂ`,
`cos z = (exp (i z) + exp (-i z)) / 2` and
`sin z = (exp (i z) - exp (-i z)) / (2i)`. -/

theorem recovered_0 (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z))) / (2 : ℂ) ∧
    Complex.sin z = (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) /
      ((2 : ℂ) * Complex.I) := by
  first
  | exact _root_.complex_trigonometric_function_definitions
  | solve | apply _root_.complex_trigonometric_function_definitions <;> assumption

#print axioms recovered_0

lemma recovered_1 (x : ℝ) :
    Summable (fun n : ℕ => |(((-1 : ℝ) ^ n * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ))|) := by
  first
  | exact _root_.helperForProposition_4_7_1_abs_even_series_summable
  | solve | apply _root_.helperForProposition_4_7_1_abs_even_series_summable <;> assumption

#print axioms recovered_1

lemma recovered_2 (x : ℝ) :
    Summable
      (fun n : ℕ => |(((-1 : ℝ) ^ n * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ))|) := by
  first
  | exact _root_.helperForProposition_4_7_1_abs_odd_series_summable
  | solve | apply _root_.helperForProposition_4_7_1_abs_odd_series_summable <;> assumption

#print axioms recovered_2

lemma recovered_3 (x : ℝ) :
    Summable (fun n : ℕ => (((-1 : ℝ) ^ n) * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ)) ∧
    Summable (fun n : ℕ => (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ)) := by
  first
  | exact _root_.helperForProposition_4_7_1_signed_series_summable
  | solve | apply _root_.helperForProposition_4_7_1_signed_series_summable <;> assumption

#print axioms recovered_3

lemma recovered_4 (x : ℝ) :
    let a : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ)
    let b : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ)
    Summable (fun n : ℕ => |a n|) ∧
    Summable (fun n : ℕ => |b n|) ∧
    Summable a ∧ Summable b := by
  first
  | exact _root_.helperForProposition_4_7_1_assemble_let_bound_goal
  | solve | apply _root_.helperForProposition_4_7_1_assemble_let_bound_goal <;> assumption

#print axioms recovered_4

theorem recovered_5 (x : ℝ) :
    let a : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ)
    let b : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ)
    Summable (fun n : ℕ => |a n|) ∧
    Summable (fun n : ℕ => |b n|) ∧
    Summable a ∧ Summable b := by
  first
  | exact _root_.real_trigonometric_series_absolutely_convergent
  | solve | apply _root_.real_trigonometric_series_absolutely_convergent <;> assumption

#print axioms recovered_5

lemma recovered_6
    (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_diff : DifferentiableAt ℝ f x₀)
    (hf_deriv_ne_zero : deriv f x₀ ≠ 0) :
    ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), f y ≠ f x₀ := by
  first
  | exact _root_.helperForProposition_4_7_2_eventually_ne_value_at_x0
  | solve | apply _root_.helperForProposition_4_7_2_eventually_ne_value_at_x0 <;> assumption

#print axioms recovered_6

lemma recovered_7
    (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_zero : f x₀ = 0)
    (h_ne_value_at_x0 : ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), f y ≠ f x₀) :
    ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), f y ≠ 0 := by
  first
  | exact _root_.helperForProposition_4_7_2_eventually_ne_zero
  | solve | apply _root_.helperForProposition_4_7_2_eventually_ne_zero <;> assumption

#print axioms recovered_7

lemma recovered_8
    (x₀ : ℝ) {P : ℝ → Prop}
    (hP : ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), P y) :
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → P y := by
  first
  | exact _root_.helperForProposition_4_7_2_radius_from_eventually_punctured
  | solve | apply _root_.helperForProposition_4_7_2_radius_from_eventually_punctured <;> assumption

#print axioms recovered_8

theorem recovered_9
    (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_diff : DifferentiableAt ℝ f x₀)
    (hf_zero : f x₀ = 0)
    (hf_deriv_ne_zero : deriv f x₀ ≠ 0) :
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → f y ≠ 0 := by
  first
  | exact _root_.isolated_zero_of_differentiableAt_deriv_ne_zero
  | solve | apply _root_.isolated_zero_of_differentiableAt_deriv_ne_zero <;> assumption

#print axioms recovered_9

theorem recovered_10 :
    ∃ c > 0, ∀ x : ℝ, 0 < x ∧ x < c → Real.sin x ≠ 0 := by
  first
  | exact _root_.exists_pos_radius_sine_ne_zero_right_of_zero
  | solve | apply _root_.exists_pos_radius_sine_ne_zero_right_of_zero <;> assumption

#print axioms recovered_10

lemma recovered_11 (x : ℝ) :
    Real.sin x ∈ Set.Icc (-1) 1 := by
  first
  | exact _root_.helperForTheorem_4_7_1_sine_mem_Icc
  | solve | apply _root_.helperForTheorem_4_7_1_sine_mem_Icc <;> assumption

#print axioms recovered_11

lemma recovered_12 (x : ℝ) :
    Real.cos x ∈ Set.Icc (-1) 1 := by
  first
  | exact _root_.helperForTheorem_4_7_1_cosine_mem_Icc
  | solve | apply _root_.helperForTheorem_4_7_1_cosine_mem_Icc <;> assumption

#print axioms recovered_12

theorem recovered_13 (x : ℝ) :
    Real.sin x ^ 2 + Real.cos x ^ 2 = 1 ∧
    Real.sin x ∈ Set.Icc (-1) 1 ∧
    Real.cos x ∈ Set.Icc (-1) 1 := by
  first
  | exact _root_.real_sine_cosine_pythagorean_identity_and_bounds
  | solve | apply _root_.real_sine_cosine_pythagorean_identity_and_bounds <;> assumption

#print axioms recovered_13

lemma recovered_14 (x : ℝ) :
    deriv Real.sin x = Real.cos x := by
  first
  | exact _root_.helperForTheorem_4_7_2_sin_deriv_pointwise
  | solve | apply _root_.helperForTheorem_4_7_2_sin_deriv_pointwise <;> assumption

#print axioms recovered_14

lemma recovered_15 (x : ℝ) :
    deriv Real.cos x = -Real.sin x := by
  first
  | exact _root_.helperForTheorem_4_7_2_cos_deriv_pointwise
  | solve | apply _root_.helperForTheorem_4_7_2_cos_deriv_pointwise <;> assumption

#print axioms recovered_15

theorem recovered_16 (x : ℝ) :
    deriv Real.sin x = Real.cos x ∧
    deriv Real.cos x = -Real.sin x := by
  first
  | exact _root_.real_sine_cosine_derivative_formulas
  | solve | apply _root_.real_sine_cosine_derivative_formulas <;> assumption

#print axioms recovered_16

theorem recovered_17 (x : ℝ) :
    Real.sin (-x) = -Real.sin x ∧
    Real.cos (-x) = Real.cos x := by
  first
  | exact _root_.real_sine_odd_and_cosine_even
  | solve | apply _root_.real_sine_odd_and_cosine_even <;> assumption

#print axioms recovered_17

theorem recovered_18 (x y : ℝ) :
    Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y ∧
    Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y := by
  first
  | exact _root_.real_sine_cosine_addition_formulas
  | solve | apply _root_.real_sine_cosine_addition_formulas <;> assumption

#print axioms recovered_18

theorem recovered_19 :
    Real.sin 0 = 0 ∧ Real.cos 0 = 1 := by
  first
  | exact _root_.real_sine_and_cosine_at_zero
  | solve | apply _root_.real_sine_and_cosine_at_zero <;> assumption

#print axioms recovered_19

lemma recovered_20 :
    ∃ x : ℝ, 0 < x ∧ Real.sin x = 0 := by
  first
  | exact _root_.exists_positive_real_with_sine_zero
  | solve | apply _root_.exists_positive_real_with_sine_zero <;> assumption

#print axioms recovered_20

noncomputable def recovered_21 : ℝ :=
  sInf {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0}

/-  Definition 4.7.3: The tangent function is the map
`tan : (-π/2, π/2) → ℝ` defined by `tan(x) = sin x / cos x`. -/

example : @recovered_21 = @_root_.firstPositiveSineZero := rfl
#print axioms recovered_21

noncomputable def recovered_22 : Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2) → ℝ :=
  fun x => Real.sin x / Real.cos x

/-  Definition 4.7.4: Define `f : ℝ → ℝ` by
`f(x) = ∑' n = 1..∞, 4^{-n} * cos(32^n * π * x)`.
Equivalently (reindexing by `n : ℕ`),
`f(x) = ∑' n, (1 / 4^(n+1)) * cos(32^(n+1) * π * x)`. -/

example : @recovered_22 = @_root_.tangentFunction := rfl
#print axioms recovered_22

noncomputable def recovered_23 : ℝ → ℝ :=
  fun x =>
    ∑' n : ℕ,
      (1 / (4 : ℝ) ^ (n + 1)) * Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)

/-  Helper for Proposition 4.7.8: every positive real zero of `Real.sin` is at least `π`. -/

example : @recovered_23 = @_root_.scaledCosineSeriesFunction := rfl
#print axioms recovered_23

lemma recovered_24
    (t : ℝ) (ht_pos : 0 < t) (ht_sin : Real.sin t = 0) :
    Real.pi ≤ t := by
  first
  | exact _root_.helperForProposition_4_7_8_pi_le_of_positive_sine_zero
  | solve | apply _root_.helperForProposition_4_7_8_pi_le_of_positive_sine_zero <;> assumption

#print axioms recovered_24

lemma recovered_25 :
    firstPositiveSineZero = Real.pi := by
  first
  | exact _root_.helperForProposition_4_7_8_firstPositiveSineZero_eq_pi
  | solve | apply _root_.helperForProposition_4_7_8_firstPositiveSineZero_eq_pi <;> assumption

#print axioms recovered_25

lemma recovered_26 :
    DifferentiableOn ℝ Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  first
  | exact _root_.helperForProposition_4_7_8_differentiableOn_tan_Ioo
  | solve | apply _root_.helperForProposition_4_7_8_differentiableOn_tan_Ioo <;> assumption

#print axioms recovered_26

lemma recovered_27 :
    ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      deriv Real.tan x = 1 + Real.tan x ^ 2 := by
  first
  | exact _root_.helperForProposition_4_7_8_deriv_tan_eq_one_add_tan_sq_on_Ioo
  | solve | apply _root_.helperForProposition_4_7_8_deriv_tan_eq_one_add_tan_sq_on_Ioo <;> assumption

#print axioms recovered_27

lemma recovered_28 :
    Function.Bijective (fun x : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) => Real.tan x.1) := by
  first
  | exact _root_.helperForProposition_4_7_8_bijective_tan_subtype
  | solve | apply _root_.helperForProposition_4_7_8_bijective_tan_subtype <;> assumption

#print axioms recovered_28

theorem recovered_29 :
    DifferentiableOn ℝ (fun x : ℝ => Real.sin x / Real.cos x)
      (Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2)) ∧
    (∀ x ∈ Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2),
      deriv (fun y : ℝ => Real.sin y / Real.cos y) x =
        1 + (Real.sin x / Real.cos x) ^ 2) ∧
    StrictMonoOn (fun x : ℝ => Real.sin x / Real.cos x)
      (Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2)) ∧
    Filter.Tendsto (fun x : ℝ => Real.sin x / Real.cos x)
      (nhdsWithin (firstPositiveSineZero / 2) (Set.Iio (firstPositiveSineZero / 2))) Filter.atTop ∧
    Filter.Tendsto (fun x : ℝ => Real.sin x / Real.cos x)
      (nhdsWithin (-(firstPositiveSineZero / 2)) (Set.Ioi (-(firstPositiveSineZero / 2)))) Filter.atBot ∧
    Function.Bijective
      (fun x : Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2) =>
        Real.sin x.1 / Real.cos x.1) := by
  first
  | exact _root_.tangent_differentiableOn_deriv_strictMono_limits_and_bijective
  | solve | apply _root_.tangent_differentiableOn_deriv_strictMono_limits_and_bijective <;> assumption

#print axioms recovered_29

lemma recovered_30 :
    Differentiable ℝ Real.arctan := by
  first
  | exact _root_.helperForProposition_4_7_9_differentiable_arctan_global
  | solve | apply _root_.helperForProposition_4_7_9_differentiable_arctan_global <;> assumption

#print axioms recovered_30

lemma recovered_31 (x : ℝ) :
    deriv Real.arctan x = 1 / (1 + x ^ 2) := by
  first
  | exact _root_.helperForProposition_4_7_9_deriv_arctan_pointwise
  | solve | apply _root_.helperForProposition_4_7_9_deriv_arctan_pointwise <;> assumption

#print axioms recovered_31

lemma recovered_32 (x : ℝ) :
    deriv Real.arctan x = 1 / (1 + x ^ 2) := by
  first
  | exact _root_.helperForProposition_4_7_9_deriv_arctan_pointwise_alt
  | solve | apply _root_.helperForProposition_4_7_9_deriv_arctan_pointwise_alt <;> assumption

#print axioms recovered_32

theorem recovered_33 :
    Differentiable ℝ Real.arctan ∧
    ∀ x : ℝ, deriv Real.arctan x = 1 / (1 + x ^ 2) := by
  first
  | exact _root_.arctan_differentiable_and_deriv
  | solve | apply _root_.arctan_differentiable_and_deriv <;> assumption

#print axioms recovered_33

theorem recovered_34
    {x : ℝ} (hx : |x| < 1) :
    Real.arctan x =
      ∑' n : ℕ, (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (2 * n + 1 : ℝ) := by
  first
  | exact _root_.arctan_eq_tsum_powerSeries_of_abs_lt_one
  | solve | apply _root_.arctan_eq_tsum_powerSeries_of_abs_lt_one <;> assumption

#print axioms recovered_34

lemma recovered_35 :
    Set.Nonempty {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0} ∧
    BddBelow {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0} := by
  first
  | exact _root_.helperForProposition_4_7_4_positiveSineZeroSet_nonempty_bddBelow
  | solve | apply _root_.helperForProposition_4_7_4_positiveSineZeroSet_nonempty_bddBelow <;> assumption

#print axioms recovered_35

lemma recovered_36
    (t : ℝ) (ht_pos : 0 < t) (ht_sin : Real.sin t = 0) :
    Real.pi ≤ t := by
  first
  | exact _root_.helperForProposition_4_7_4_pi_le_of_positive_sine_zero
  | solve | apply _root_.helperForProposition_4_7_4_pi_le_of_positive_sine_zero <;> assumption

#print axioms recovered_36

lemma recovered_37 :
    firstPositiveSineZero = Real.pi := by
  first
  | exact _root_.helperForProposition_4_7_4_firstPositiveSineZero_eq_pi
  | solve | apply _root_.helperForProposition_4_7_4_firstPositiveSineZero_eq_pi <;> assumption

#print axioms recovered_37

lemma recovered_38
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ Real.sin θ = x ∧ Real.cos θ = y := by
  first
  | exact _root_.helperForProposition_4_7_4_exists_angle_in_Ioc_neg_pi_pi
  | solve | apply _root_.helperForProposition_4_7_4_exists_angle_in_Ioc_neg_pi_pi <;> assumption

#print axioms recovered_38

lemma recovered_39
    (x y θ₁ θ₂ : ℝ)
    (hθ₁ : θ₁ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hθ₂ : θ₂ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsin₁ : Real.sin θ₁ = x)
    (hcos₁ : Real.cos θ₁ = y)
    (hsin₂ : Real.sin θ₂ = x)
    (hcos₂ : Real.cos θ₂ = y) :
    θ₁ = θ₂ := by
  first
  | exact _root_.helperForProposition_4_7_4_angle_unique_in_Ioc_neg_pi_pi
  | solve | apply _root_.helperForProposition_4_7_4_angle_unique_in_Ioc_neg_pi_pi <;> assumption

#print axioms recovered_39

theorem recovered_40
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃! θ : ℝ,
      θ ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      Real.sin θ = x ∧ Real.cos θ = y := by
  first
  | exact _root_.existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one
  | solve | apply _root_.existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one <;> assumption

#print axioms recovered_40

lemma recovered_41 (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  first
  | exact _root_.helperForProposition_4_7_5_norm_exp_I_mul_real
  | solve | apply _root_.helperForProposition_4_7_5_norm_exp_I_mul_real <;> assumption

#print axioms recovered_41

lemma recovered_42
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s := by
  first
  | exact _root_.helperForProposition_4_7_5_radius_eq_of_scaled_exp_eq
  | solve | apply _root_.helperForProposition_4_7_5_radius_eq_of_scaled_exp_eq <;> assumption

#print axioms recovered_42

lemma recovered_43
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hrs : r = s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
  first
  | exact _root_.helperForProposition_4_7_5_exp_eq_of_radius_eq
  | solve | apply _root_.helperForProposition_4_7_5_exp_eq_of_radius_eq <;> assumption

#print axioms recovered_43

lemma recovered_44
    (θ α : ℝ)
    (hExpEq : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (α : ℂ))) :
    ∃ k : ℤ, θ = α + 2 * Real.pi * (k : ℝ) := by
  first
  | exact _root_.helperForProposition_4_7_5_angle_shift_of_exp_I_eq
  | solve | apply _root_.helperForProposition_4_7_5_angle_shift_of_exp_I_eq <;> assumption

#print axioms recovered_44

theorem recovered_45
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s ∧ ∃ k : ℤ, θ = α + 2 * Real.pi * (k : ℝ) := by
  first
  | exact _root_.complex_polar_exp_eq_iff
  | solve | apply _root_.complex_polar_exp_eq_iff <;> assumption

#print axioms recovered_45

lemma recovered_46
    (z : ℂ) (hz : z ≠ 0) :
    ∃ p : ℝ × ℝ,
      0 < p.1 ∧
      p.2 ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  first
  | exact _root_.helperForProposition_4_7_6_exists_polar_witness
  | solve | apply _root_.helperForProposition_4_7_6_exists_polar_witness <;> assumption

#print axioms recovered_46

lemma recovered_47
    {θ α : ℝ} {k : ℤ}
    (hθ : θ ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hα : α ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hEq : θ = α + 2 * Real.pi * (k : ℝ)) :
    k = 0 := by
  exact _root_.helperForProposition_4_7_6_int_shift_zero_of_interval_bounds (θ := θ) (α := α) (k := k) hθ hα hEq

#print axioms recovered_47

lemma recovered_48
    {z : ℂ} {r s θ α : ℝ}
    (hr : 0 < r)
    (hs : 0 < s)
    (hθ : θ ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hα : α ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hEqR : z = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    (hEqS : z = (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s ∧ θ = α := by
  first
  | exact _root_.helperForProposition_4_7_6_radius_angle_unique
  | solve | apply _root_.helperForProposition_4_7_6_radius_angle_unique <;> assumption

#print axioms recovered_48

theorem recovered_49
    (z : ℂ) (hz : z ≠ 0) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧
      p.2 ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  first
  | exact _root_.complex_existsUnique_polar_coordinates_Ioc
  | solve | apply _root_.complex_existsUnique_polar_coordinates_Ioc <;> assumption

#print axioms recovered_49

lemma recovered_50 (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  first
  | exact _root_.helperForTheorem_4_7_6_exp_I_mul_ofReal
  | solve | apply _root_.helperForTheorem_4_7_6_exp_I_mul_ofReal <;> assumption

#print axioms recovered_50

lemma recovered_51 (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  first
  | exact _root_.helperForTheorem_4_7_6_exp_neg_I_mul_ofReal
  | solve | apply _root_.helperForTheorem_4_7_6_exp_neg_I_mul_ofReal <;> assumption

#print axioms recovered_51

lemma recovered_52 (x : ℝ) :
    Real.cos x = Complex.re (Complex.exp (Complex.I * (x : ℂ))) ∧
    Real.sin x = Complex.im (Complex.exp (Complex.I * (x : ℂ))) := by
  first
  | exact _root_.helperForTheorem_4_7_6_re_im_of_exp_I_mul
  | solve | apply _root_.helperForTheorem_4_7_6_re_im_of_exp_I_mul <;> assumption

#print axioms recovered_52

theorem recovered_53 (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) ∧
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) ∧
    Real.cos x = Complex.re (Complex.exp (Complex.I * (x : ℂ))) ∧
    Real.sin x = Complex.im (Complex.exp (Complex.I * (x : ℂ))) := by
  first
  | exact _root_.real_euler_formula_and_real_imag_parts
  | solve | apply _root_.real_euler_formula_and_real_imag_parts <;> assumption

#print axioms recovered_53

lemma recovered_54 (θ : ℝ) :
    ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  first
  | exact _root_.helperForProposition_4_7_7_base_as_exp
  | solve | apply _root_.helperForProposition_4_7_7_base_as_exp <;> assumption

#print axioms recovered_54

lemma recovered_55 (θ : ℝ) (n : ℤ) :
    (n : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (((n : ℝ) * θ : ℝ) : ℂ) := by
  first
  | exact _root_.helperForProposition_4_7_7_exp_int_argument_rewrite
  | solve | apply _root_.helperForProposition_4_7_7_exp_int_argument_rewrite <;> assumption

#print axioms recovered_55

lemma recovered_56 (θ : ℝ) (n : ℤ) :
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) =
      Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
  first
  | exact _root_.helperForProposition_4_7_7_power_as_exp_scaled
  | solve | apply _root_.helperForProposition_4_7_7_power_as_exp_scaled <;> assumption

#print axioms recovered_56

lemma recovered_57 (θ : ℝ) (n : ℤ) :
    Real.cos ((n : ℝ) * θ) =
      Complex.re (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    Real.sin ((n : ℝ) * θ) =
      Complex.im (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) := by
  first
  | exact _root_.helperForProposition_4_7_7_re_im_from_power
  | solve | apply _root_.helperForProposition_4_7_7_re_im_from_power <;> assumption

#print axioms recovered_57

theorem recovered_58 (θ : ℝ) (n : ℤ) :
    Real.cos ((n : ℝ) * θ) =
      Complex.re (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    Real.sin ((n : ℝ) * θ) =
      Complex.im (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) =
      (Real.cos ((n : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
  first
  | exact _root_.de_moivre_identities_integer_powers
  | solve | apply _root_.de_moivre_identities_integer_powers <;> assumption

#print axioms recovered_58

lemma recovered_59 :
    Set.Nonempty {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0} ∧
    BddBelow {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0} := by
  first
  | exact _root_.helperForTheorem_4_7_7_positiveSineZeroSet_nonempty_bddBelow
  | solve | apply _root_.helperForTheorem_4_7_7_positiveSineZeroSet_nonempty_bddBelow <;> assumption

#print axioms recovered_59

lemma recovered_60
    (y : ℝ) (hy_pos : 0 < y) (hy_sin : Real.sin y = 0) :
    Real.pi ≤ y := by
  first
  | exact _root_.helperForTheorem_4_7_7_pi_is_lower_bound_of_positive_sine_zeros
  | solve | apply _root_.helperForTheorem_4_7_7_pi_is_lower_bound_of_positive_sine_zeros <;> assumption

#print axioms recovered_60

lemma recovered_61 :
    firstPositiveSineZero = Real.pi := by
  first
  | exact _root_.helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  | solve | apply _root_.helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi <;> assumption

#print axioms recovered_61

lemma recovered_62
    (hpi : firstPositiveSineZero = Real.pi) :
    (∀ x : ℝ,
      Real.cos (x + firstPositiveSineZero) = -Real.cos x ∧
      Real.sin (x + firstPositiveSineZero) = -Real.sin x) ∧
    (∀ x : ℝ,
      Real.cos (x + 2 * firstPositiveSineZero) = Real.cos x ∧
      Real.sin (x + 2 * firstPositiveSineZero) = Real.sin x) ∧
    Function.Periodic Real.cos (2 * firstPositiveSineZero) ∧
    Function.Periodic Real.sin (2 * firstPositiveSineZero) := by
  first
  | exact _root_.helperForTheorem_4_7_7_transport_antiperiodic_periodic
  | solve | apply _root_.helperForTheorem_4_7_7_transport_antiperiodic_periodic <;> assumption

#print axioms recovered_62

theorem recovered_63 :
    (∀ x : ℝ,
      Real.cos (x + firstPositiveSineZero) = -Real.cos x ∧
      Real.sin (x + firstPositiveSineZero) = -Real.sin x) ∧
    (∀ x : ℝ,
      Real.cos (x + 2 * firstPositiveSineZero) = Real.cos x ∧
      Real.sin (x + 2 * firstPositiveSineZero) = Real.sin x) ∧
    Function.Periodic Real.cos (2 * firstPositiveSineZero) ∧
    Function.Periodic Real.sin (2 * firstPositiveSineZero) := by
  first
  | exact _root_.real_sine_cosine_pi_antiperiodicity_and_two_pi_periodicity
  | solve | apply _root_.real_sine_cosine_pi_antiperiodicity_and_two_pi_periodicity <;> assumption

#print axioms recovered_63

lemma recovered_64 :
    firstPositiveSineZero ≠ 0 := by
  first
  | exact _root_.helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero
  | solve | apply _root_.helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero <;> assumption

#print axioms recovered_64

lemma recovered_65 (x : ℝ) (n : ℤ) :
    x / firstPositiveSineZero = (n : ℝ) ↔ x = (n : ℝ) * Real.pi := by
  first
  | exact _root_.helperForTheorem_4_7_8_div_eq_int_iff_mul_eq_int_pi
  | solve | apply _root_.helperForTheorem_4_7_8_div_eq_int_iff_mul_eq_int_pi <;> assumption

#print axioms recovered_65

lemma recovered_66 (x : ℝ) :
    (∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ)) ↔
      (∃ n : ℤ, x = (n : ℝ) * Real.pi) := by
  first
  | exact _root_.helperForTheorem_4_7_8_exists_div_eq_int_iff_exists_mul_eq_int_pi
  | solve | apply _root_.helperForTheorem_4_7_8_exists_div_eq_int_iff_exists_mul_eq_int_pi <;> assumption

#print axioms recovered_66

theorem recovered_67 (x : ℝ) :
    Real.sin x = 0 ↔ ∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ) := by
  first
  | exact _root_.real_sine_eq_zero_iff_div_firstPositiveSineZero_integer
  | solve | apply _root_.real_sine_eq_zero_iff_div_firstPositiveSineZero_integer <;> assumption

#print axioms recovered_67
end Section07
end Chap04



end Recovery_F_fd9f55ed20bb70922a224335
