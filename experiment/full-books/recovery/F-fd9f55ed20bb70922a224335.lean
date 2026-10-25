import Lean
import Mathlib
import Analysis2_Tao_2022.Chap04.section07_part1
import ReasLib.Analysis.Calculus.IsolatedZeros
import ReasLib.Analysis.Complex.Polar
import ReasLib.Analysis.Complex.Trigonometric
import ReasLib.Analysis.SpecialFunctions.Trigonometric
import ReasLib.Analysis.Weierstrass
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fd9f55ed20bb70922a224335

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap04
section Section07

                                                                 
                                          
                                             

theorem recovered_0 (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z))) / (2 : ℂ) ∧
    Complex.sin z = (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) /
      ((2 : ℂ) * Complex.I) := by
  first
  | exact _root_.complex_trigonometric_function_definitions
  | exact _root_.complex_trigonometric_function_definitions (z := z)
  | solve | apply _root_.complex_trigonometric_function_definitions <;> assumption
  | solve | symm; apply _root_.complex_trigonometric_function_definitions <;> assumption

#print axioms recovered_0
alias «complex_trigonometric_function_definitions» := recovered_0

lemma recovered_1 (x : ℝ) :
    Summable (fun n : ℕ => |(((-1 : ℝ) ^ n * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ))|) := by
  simpa [abs_mul, abs_div, abs_pow] using (Real.hasSum_cosh |x|).summable
#print axioms recovered_1
alias «helperForProposition_4_7_1_abs_even_series_summable» := recovered_1

lemma recovered_2 (x : ℝ) :
    Summable
      (fun n : ℕ => |(((-1 : ℝ) ^ n * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ))|) := by
  simpa [abs_mul, abs_div, abs_pow] using (Real.hasSum_sinh |x|).summable
#print axioms recovered_2
alias «helperForProposition_4_7_1_abs_odd_series_summable» := recovered_2

lemma recovered_3 (x : ℝ) :
    Summable (fun n : ℕ => (((-1 : ℝ) ^ n) * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ)) ∧
    Summable (fun n : ℕ => (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ)) := by
  constructor
  · simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using (Real.hasSum_cos x).summable
  · simpa [mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using (Real.hasSum_sin x).summable
#print axioms recovered_3
alias «helperForProposition_4_7_1_signed_series_summable» := recovered_3

lemma recovered_4 (x : ℝ) :
    let a : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n)) / (Nat.factorial (2 * n) : ℝ)
    let b : ℕ → ℝ :=
      fun n => (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (Nat.factorial (2 * n + 1) : ℝ)
    Summable (fun n : ℕ => |a n|) ∧
    Summable (fun n : ℕ => |b n|) ∧
    Summable a ∧ Summable b := by
  first
  | exact _root_.real_trigonometric_series_absolutely_convergent
  | exact _root_.real_trigonometric_series_absolutely_convergent (x := x)
  | solve | apply _root_.real_trigonometric_series_absolutely_convergent <;> assumption
  | solve | symm; apply _root_.real_trigonometric_series_absolutely_convergent <;> assumption

#print axioms recovered_4
alias «helperForProposition_4_7_1_assemble_let_bound_goal» := recovered_4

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
  | exact _root_.real_trigonometric_series_absolutely_convergent (x := x)
  | solve | apply _root_.real_trigonometric_series_absolutely_convergent <;> assumption
  | solve | symm; apply _root_.real_trigonometric_series_absolutely_convergent <;> assumption

#print axioms recovered_5
alias «real_trigonometric_series_absolutely_convergent» := recovered_5

lemma recovered_6
    (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_diff : DifferentiableAt ℝ f x₀)
    (hf_deriv_ne_zero : deriv f x₀ ≠ 0) :
    ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), f y ≠ f x₀ := by
  simpa [nhdsWithin, Set.compl_singleton_eq] using
    (hf_diff.hasDerivAt.eventually_ne (c := f x₀) hf_deriv_ne_zero)
#print axioms recovered_6
alias «helperForProposition_4_7_2_eventually_ne_value_at_x0» := recovered_6

lemma recovered_7
    (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_zero : f x₀ = 0)
    (h_ne_value_at_x0 : ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), f y ≠ f x₀) :
    ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), f y ≠ 0 := by
  filter_upwards [h_ne_value_at_x0] with y hy
  simpa [hf_zero] using hy
#print axioms recovered_7
alias «helperForProposition_4_7_2_eventually_ne_zero» := recovered_7

lemma recovered_8
    (x₀ : ℝ) {P : ℝ → Prop}
    (hP : ∀ᶠ y in nhdsWithin x₀ (({x₀} : Set ℝ)ᶜ), P y) :
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → P y := by
  first
  | exact _root_.helperForProposition_4_7_2_radius_from_eventually_punctured
  | exact _root_.helperForProposition_4_7_2_radius_from_eventually_punctured (x₀ := x₀) (P := P) (hP := hP)
  | solve | apply _root_.helperForProposition_4_7_2_radius_from_eventually_punctured <;> assumption
  | solve | symm; apply _root_.helperForProposition_4_7_2_radius_from_eventually_punctured <;> assumption

#print axioms recovered_8
alias «helperForProposition_4_7_2_radius_from_eventually_punctured» := recovered_8

theorem recovered_9
    (f : ℝ → ℝ) (x₀ : ℝ)
    (hf_diff : DifferentiableAt ℝ f x₀)
    (hf_zero : f x₀ = 0)
    (hf_deriv_ne_zero : deriv f x₀ ≠ 0) :
    ∃ c > 0, ∀ y : ℝ, 0 < |y - x₀| ∧ |y - x₀| < c → f y ≠ 0 := by
  first
  | exact _root_.Real.isolated_zero_of_differentiableAt_deriv_ne_zero
  | exact _root_.Real.isolated_zero_of_differentiableAt_deriv_ne_zero (f := f) (x₀ := x₀) (hf_diff := hf_diff) (hf_zero := hf_zero) (hf_deriv_ne_zero := hf_deriv_ne_zero)
  | solve | apply _root_.Real.isolated_zero_of_differentiableAt_deriv_ne_zero <;> assumption
  | solve | symm; apply _root_.Real.isolated_zero_of_differentiableAt_deriv_ne_zero <;> assumption

#print axioms recovered_9
alias «isolated_zero_of_differentiableAt_deriv_ne_zero» := recovered_9

theorem recovered_10 :
    ∃ c > 0, ∀ x : ℝ, 0 < x ∧ x < c → Real.sin x ≠ 0 := by
  first
  | exact _root_.exists_pos_radius_sine_ne_zero_right_of_zero
  | solve | apply _root_.exists_pos_radius_sine_ne_zero_right_of_zero <;> assumption
  | solve | symm; apply _root_.exists_pos_radius_sine_ne_zero_right_of_zero <;> assumption

#print axioms recovered_10
alias «exists_pos_radius_sine_ne_zero_right_of_zero» := recovered_10

lemma recovered_11 (x : ℝ) :
    Real.sin x ∈ Set.Icc (-1) 1 := by
  first
  | exact _root_.Real.sin_mem_Icc
  | exact _root_.Real.sin_mem_Icc (x := x)
  | solve | apply _root_.Real.sin_mem_Icc <;> assumption
  | solve | symm; apply _root_.Real.sin_mem_Icc <;> assumption

#print axioms recovered_11
alias «helperForTheorem_4_7_1_sine_mem_Icc» := recovered_11

lemma recovered_12 (x : ℝ) :
    Real.cos x ∈ Set.Icc (-1) 1 := by
  first
  | exact _root_.Real.cos_mem_Icc
  | exact _root_.Real.cos_mem_Icc (x := x)
  | solve | apply _root_.Real.cos_mem_Icc <;> assumption
  | solve | symm; apply _root_.Real.cos_mem_Icc <;> assumption

#print axioms recovered_12
alias «helperForTheorem_4_7_1_cosine_mem_Icc» := recovered_12

theorem recovered_13 (x : ℝ) :
    Real.sin x ^ 2 + Real.cos x ^ 2 = 1 ∧
    Real.sin x ∈ Set.Icc (-1) 1 ∧
    Real.cos x ∈ Set.Icc (-1) 1 := by
  first
  | exact _root_.real_sine_cosine_pythagorean_identity_and_bounds
  | exact _root_.real_sine_cosine_pythagorean_identity_and_bounds (x := x)
  | solve | apply _root_.real_sine_cosine_pythagorean_identity_and_bounds <;> assumption
  | solve | symm; apply _root_.real_sine_cosine_pythagorean_identity_and_bounds <;> assumption

#print axioms recovered_13
alias «real_sine_cosine_pythagorean_identity_and_bounds» := recovered_13

lemma recovered_14 (x : ℝ) :
    deriv Real.sin x = Real.cos x := by
  exact (Real.hasDerivAt_sin x).deriv
#print axioms recovered_14
alias «helperForTheorem_4_7_2_sin_deriv_pointwise» := recovered_14

lemma recovered_15 (x : ℝ) :
    deriv Real.cos x = -Real.sin x := by
  first
  | exact _root_.Real.deriv_cos
  | exact _root_.Real.deriv_cos (x := x)
  | solve | apply _root_.Real.deriv_cos <;> assumption
  | solve | symm; apply _root_.Real.deriv_cos <;> assumption

#print axioms recovered_15
alias «helperForTheorem_4_7_2_cos_deriv_pointwise» := recovered_15

theorem recovered_16 (x : ℝ) :
    deriv Real.sin x = Real.cos x ∧
    deriv Real.cos x = -Real.sin x := by
  first
  | exact _root_.real_sine_cosine_derivative_formulas
  | exact _root_.real_sine_cosine_derivative_formulas (x := x)
  | solve | apply _root_.real_sine_cosine_derivative_formulas <;> assumption
  | solve | symm; apply _root_.real_sine_cosine_derivative_formulas <;> assumption

#print axioms recovered_16
alias «real_sine_cosine_derivative_formulas» := recovered_16

theorem recovered_17 (x : ℝ) :
    Real.sin (-x) = -Real.sin x ∧
    Real.cos (-x) = Real.cos x := by
  first
  | exact _root_.real_sine_odd_and_cosine_even
  | exact _root_.real_sine_odd_and_cosine_even (x := x)
  | solve | apply _root_.real_sine_odd_and_cosine_even <;> assumption
  | solve | symm; apply _root_.real_sine_odd_and_cosine_even <;> assumption

#print axioms recovered_17
alias «real_sine_odd_and_cosine_even» := recovered_17

theorem recovered_18 (x y : ℝ) :
    Real.cos (x + y) = Real.cos x * Real.cos y - Real.sin x * Real.sin y ∧
    Real.sin (x + y) = Real.sin x * Real.cos y + Real.cos x * Real.sin y := by
  first
  | exact _root_.real_sine_cosine_addition_formulas
  | exact _root_.real_sine_cosine_addition_formulas (x := x) (y := y)
  | solve | apply _root_.real_sine_cosine_addition_formulas <;> assumption
  | solve | symm; apply _root_.real_sine_cosine_addition_formulas <;> assumption

#print axioms recovered_18
alias «real_sine_cosine_addition_formulas» := recovered_18

theorem recovered_19 :
    Real.sin 0 = 0 ∧ Real.cos 0 = 1 := by
  first
  | exact _root_.real_sine_and_cosine_at_zero
  | solve | apply _root_.real_sine_and_cosine_at_zero <;> assumption
  | solve | symm; apply _root_.real_sine_and_cosine_at_zero <;> assumption

#print axioms recovered_19
alias «real_sine_and_cosine_at_zero» := recovered_19

lemma recovered_20 :
    ∃ x : ℝ, 0 < x ∧ Real.sin x = 0 := by
  first
  | exact _root_.exists_positive_real_with_sine_zero
  | solve | apply _root_.exists_positive_real_with_sine_zero <;> assumption
  | solve | symm; apply _root_.exists_positive_real_with_sine_zero <;> assumption

#print axioms recovered_20
alias «exists_positive_real_with_sine_zero» := recovered_20

noncomputable def recovered_21 : ℝ :=
  sInf {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0}

                                                     
                                                               

example : @recovered_21 = (by first | exact @_root_.firstPositiveSineZero | (apply _root_.firstPositiveSineZero <;> assumption) | (intros; apply _root_.firstPositiveSineZero <;> assumption)) := rfl
#print axioms recovered_21
noncomputable abbrev firstPositiveSineZero : ℝ :=
  sInf {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0}

                                                     
                                                               

noncomputable def recovered_22 : Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2) → ℝ :=
  fun x => Real.sin x / Real.cos x

                                           
                                                 
                                     
                                                        

example : @recovered_22 = (by first | exact @_root_.tangentFunction | (apply _root_.tangentFunction <;> assumption) | (intros; apply _root_.tangentFunction <;> assumption)) := rfl
#print axioms recovered_22
noncomputable abbrev tangentFunction : Set.Ioo (-(firstPositiveSineZero / 2)) (firstPositiveSineZero / 2) → ℝ :=
  fun x => Real.sin x / Real.cos x

                                           
                                                 
                                     
                                                        

noncomputable def recovered_23 : ℝ → ℝ :=
  fun x =>
    ∑' n : ℕ,
      (1 / (4 : ℝ) ^ (n + 1)) * Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)

                                                                                            

theorem recovered_owner_equation_23  : recovered_23  = (_root_.scaledCosineSeriesFunction) := by
  funext x
  simp only [recovered_23, _root_.scaledCosineSeriesFunction, Weierstrass.function,
    firstPositiveSineZero, Real.sInf_pos_sin_zero_eq_pi, one_div]
#print axioms recovered_owner_equation_23
#print axioms recovered_23
noncomputable abbrev scaledCosineSeriesFunction : ℝ → ℝ :=
  fun x =>
    ∑' n : ℕ,
      (1 / (4 : ℝ) ^ (n + 1)) * Real.cos (((32 : ℝ) ^ (n + 1)) * firstPositiveSineZero * x)

                                                                                            

lemma recovered_24
    (t : ℝ) (ht_pos : 0 < t) (ht_sin : Real.sin t = 0) :
    Real.pi ≤ t := by
  first
  | exact _root_.Real.pi_le_of_pos_of_sin_eq_zero
  | exact _root_.Real.pi_le_of_pos_of_sin_eq_zero (t := t) (ht_pos := ht_pos) (ht_sin := ht_sin)
  | solve | apply _root_.Real.pi_le_of_pos_of_sin_eq_zero <;> assumption
  | solve | symm; apply _root_.Real.pi_le_of_pos_of_sin_eq_zero <;> assumption

#print axioms recovered_24
alias «helperForProposition_4_7_8_pi_le_of_positive_sine_zero» := recovered_24

lemma recovered_25 :
    firstPositiveSineZero = Real.pi := by
  first
  | exact _root_.Real.sInf_pos_sin_zero_eq_pi
  | solve | apply _root_.Real.sInf_pos_sin_zero_eq_pi <;> assumption
  | solve | symm; apply _root_.Real.sInf_pos_sin_zero_eq_pi <;> assumption

#print axioms recovered_25
alias «helperForProposition_4_7_8_firstPositiveSineZero_eq_pi» := recovered_25

lemma recovered_26 :
    DifferentiableOn ℝ Real.tan (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro x hx
  exact (Real.differentiableAt_tan_of_mem_Ioo hx).differentiableWithinAt
#print axioms recovered_26
alias «helperForProposition_4_7_8_differentiableOn_tan_Ioo» := recovered_26

lemma recovered_27 :
    ∀ x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      deriv Real.tan x = 1 + Real.tan x ^ 2 := by
  intro x hx
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
  have hcos_ne : Real.cos x ≠ 0 := ne_of_gt hcos_pos
  have hcos_sq_ne : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne
  have htan_sq : 1 + Real.tan x ^ 2 = 1 / Real.cos x ^ 2 := by
    apply (eq_div_iff hcos_sq_ne).2
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (Real.one_add_tan_sq_mul_cos_sq_eq_one hcos_ne)
  calc
    deriv Real.tan x = 1 / Real.cos x ^ 2 := (Real.hasDerivAt_tan_of_mem_Ioo hx).deriv
    _ = 1 + Real.tan x ^ 2 := by
      symm
      exact htan_sq
#print axioms recovered_27
alias «helperForProposition_4_7_8_deriv_tan_eq_one_add_tan_sq_on_Ioo» := recovered_27

lemma recovered_28 :
    Function.Bijective (fun x : Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) => Real.tan x.1) := by
  simpa using Real.tanOrderIso.bijective
#print axioms recovered_28
alias «helperForProposition_4_7_8_bijective_tan_subtype» := recovered_28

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
  | solve | symm; apply _root_.tangent_differentiableOn_deriv_strictMono_limits_and_bijective <;> assumption

#print axioms recovered_29
alias «tangent_differentiableOn_deriv_strictMono_limits_and_bijective» := recovered_29

lemma recovered_30 :
    Differentiable ℝ Real.arctan := by
  first
  | exact _root_.Real.differentiable_arctan
  | solve | apply _root_.Real.differentiable_arctan <;> assumption
  | solve | symm; apply _root_.Real.differentiable_arctan <;> assumption

#print axioms recovered_30
alias «helperForProposition_4_7_9_differentiable_arctan_global» := recovered_30

lemma recovered_31 (x : ℝ) :
    deriv Real.arctan x = 1 / (1 + x ^ 2) := by
  simpa using (Real.hasDerivAt_arctan x).deriv
#print axioms recovered_31
alias «helperForProposition_4_7_9_deriv_arctan_pointwise» := recovered_31

lemma recovered_32 (x : ℝ) :
    deriv Real.arctan x = 1 / (1 + x ^ 2) := by
  simpa using congrArg (fun f : ℝ → ℝ => f x) Real.deriv_arctan
#print axioms recovered_32
alias «helperForProposition_4_7_9_deriv_arctan_pointwise_alt» := recovered_32

theorem recovered_33 :
    Differentiable ℝ Real.arctan ∧
    ∀ x : ℝ, deriv Real.arctan x = 1 / (1 + x ^ 2) := by
  first
  | exact _root_.arctan_differentiable_and_deriv
  | solve | apply _root_.arctan_differentiable_and_deriv <;> assumption
  | solve | symm; apply _root_.arctan_differentiable_and_deriv <;> assumption

#print axioms recovered_33
alias «arctan_differentiable_and_deriv» := recovered_33

theorem recovered_34
    {x : ℝ} (hx : |x| < 1) :
    Real.arctan x =
      ∑' n : ℕ, (((-1 : ℝ) ^ n) * x ^ (2 * n + 1)) / (2 * n + 1 : ℝ) := by
  first
  | exact _root_.arctan_eq_tsum_powerSeries_of_abs_lt_one
  | exact _root_.arctan_eq_tsum_powerSeries_of_abs_lt_one (x := x) (hx := hx)
  | solve | apply _root_.arctan_eq_tsum_powerSeries_of_abs_lt_one <;> assumption
  | solve | symm; apply _root_.arctan_eq_tsum_powerSeries_of_abs_lt_one <;> assumption

#print axioms recovered_34
alias «arctan_eq_tsum_powerSeries_of_abs_lt_one» := recovered_34

lemma recovered_35 :
    Set.Nonempty {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0} ∧
    BddBelow {t : ℝ | t ∈ Set.Ioi (0 : ℝ) ∧ Real.sin t = 0} := by
  constructor
  · exact ⟨Real.pi, Real.pi_pos, Real.sin_pi⟩
  · refine ⟨0, ?_⟩
    intro t ht
    exact le_of_lt ht.1
#print axioms recovered_35
alias «helperForProposition_4_7_4_positiveSineZeroSet_nonempty_bddBelow» := recovered_35

lemma recovered_36
    (t : ℝ) (ht_pos : 0 < t) (ht_sin : Real.sin t = 0) :
    Real.pi ≤ t := by
  first
  | exact _root_.Real.pi_le_of_pos_of_sin_eq_zero
  | exact _root_.Real.pi_le_of_pos_of_sin_eq_zero (t := t) (ht_pos := ht_pos) (ht_sin := ht_sin)
  | solve | apply _root_.Real.pi_le_of_pos_of_sin_eq_zero <;> assumption
  | solve | symm; apply _root_.Real.pi_le_of_pos_of_sin_eq_zero <;> assumption

#print axioms recovered_36
alias «helperForProposition_4_7_4_pi_le_of_positive_sine_zero» := recovered_36

lemma recovered_37 :
    firstPositiveSineZero = Real.pi := by
  first
  | exact _root_.Real.sInf_pos_sin_zero_eq_pi
  | solve | apply _root_.Real.sInf_pos_sin_zero_eq_pi <;> assumption
  | solve | symm; apply _root_.Real.sInf_pos_sin_zero_eq_pi <;> assumption

#print axioms recovered_37
alias «helperForProposition_4_7_4_firstPositiveSineZero_eq_pi» := recovered_37

lemma recovered_38
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, θ ∈ Set.Ioc (-Real.pi) Real.pi ∧ Real.sin θ = x ∧ Real.cos θ = y := by
  let z : ℂ := y + x * Complex.I
  have hz_norm_sq : ‖z‖ ^ 2 = 1 := by
    calc
      ‖z‖ ^ 2 = Complex.normSq z := Complex.sq_norm z
      _ = y ^ 2 + x ^ 2 := by
        simpa [z] using (Complex.normSq_add_mul_I y x)
      _ = 1 := by nlinarith [hxy]
  have hz_norm : ‖z‖ = 1 := by
    have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith [hz_norm_sq, hz_nonneg]
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hz_norm_ne_zero : ‖z‖ ≠ 0 := by
      rw [hz_norm]
      norm_num
    have hz_norm_eq_zero : ‖z‖ = 0 := by
      simpa [hz0]
    exact hz_norm_ne_zero hz_norm_eq_zero
  refine ⟨Complex.arg z, ?_⟩
  have harg_mem : Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hsin : Real.sin (Complex.arg z) = x := by
    calc
      Real.sin (Complex.arg z) = z.im / ‖z‖ := Complex.sin_arg z
      _ = x / ‖z‖ := by simp [z]
      _ = x := by rw [hz_norm, div_one]
  have hcos : Real.cos (Complex.arg z) = y := by
    calc
      Real.cos (Complex.arg z) = z.re / ‖z‖ := Complex.cos_arg hz_ne
      _ = y / ‖z‖ := by simp [z]
      _ = y := by rw [hz_norm, div_one]
  exact ⟨harg_mem, hsin, hcos⟩
#print axioms recovered_38
alias «helperForProposition_4_7_4_exists_angle_in_Ioc_neg_pi_pi» := recovered_38

lemma recovered_39
    (x y θ₁ θ₂ : ℝ)
    (hθ₁ : θ₁ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hθ₂ : θ₂ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hsin₁ : Real.sin θ₁ = x)
    (hcos₁ : Real.cos θ₁ = y)
    (hsin₂ : Real.sin θ₂ = x)
    (hcos₂ : Real.cos θ₂ = y) :
    θ₁ = θ₂ := by
  have harg₁ : Complex.arg (y + x * Complex.I) = θ₁ := by
    have hz₁ : y + x * Complex.I = Real.cos θ₁ + Real.sin θ₁ * Complex.I := by
      simpa [hcos₁, hsin₁]
    calc
      Complex.arg (y + x * Complex.I)
          = Complex.arg (Real.cos θ₁ + Real.sin θ₁ * Complex.I) := by rw [hz₁]
      _ = θ₁ := by
        simpa using (Complex.arg_cos_add_sin_mul_I hθ₁)
  have harg₂ : Complex.arg (y + x * Complex.I) = θ₂ := by
    have hz₂ : y + x * Complex.I = Real.cos θ₂ + Real.sin θ₂ * Complex.I := by
      simpa [hcos₂, hsin₂]
    calc
      Complex.arg (y + x * Complex.I)
          = Complex.arg (Real.cos θ₂ + Real.sin θ₂ * Complex.I) := by rw [hz₂]
      _ = θ₂ := by
        simpa using (Complex.arg_cos_add_sin_mul_I hθ₂)
  calc
    θ₁ = Complex.arg (y + x * Complex.I) := by
      symm
      exact harg₁
    _ = θ₂ := harg₂
#print axioms recovered_39
alias «helperForProposition_4_7_4_angle_unique_in_Ioc_neg_pi_pi» := recovered_39

theorem recovered_40
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃! θ : ℝ,
      θ ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      Real.sin θ = x ∧ Real.cos θ = y := by
  first
  | exact _root_.existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one
  | exact _root_.existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one (x := x) (y := y) (hxy := hxy)
  | solve | apply _root_.existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one <;> assumption
  | solve | symm; apply _root_.existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one <;> assumption

#print axioms recovered_40
alias «existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one» := recovered_40

lemma recovered_41 (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  first
  | exact _root_.Complex.norm_exp_I_mul_ofReal
  | exact _root_.Complex.norm_exp_I_mul_ofReal (x := x)
  | solve | apply _root_.Complex.norm_exp_I_mul_ofReal <;> assumption
  | solve | symm; apply _root_.Complex.norm_exp_I_mul_ofReal <;> assumption

#print axioms recovered_41
alias «helperForProposition_4_7_5_norm_exp_I_mul_real» := recovered_41

lemma recovered_42
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Complex.Polar.0.Complex.radius_eq_of_polar_exp_eq")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Complex.Polar.0.Complex.radius_eq_of_polar_exp_eq") (r := r) (s := s) (θ := θ) (α := α) (hr := hr) (hs := hs) (hEq := hEq)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Complex.Polar.0.Complex.radius_eq_of_polar_exp_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Complex.Polar.0.Complex.radius_eq_of_polar_exp_eq") <;> assumption

#print axioms recovered_42
alias «helperForProposition_4_7_5_radius_eq_of_scaled_exp_eq» := recovered_42

lemma recovered_43
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hrs : r = s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
  subst s
  have hr_ne : (r : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hr)
  exact mul_left_cancel₀ hr_ne hEq
#print axioms recovered_43
alias «helperForProposition_4_7_5_exp_eq_of_radius_eq» := recovered_43

lemma recovered_44
    (θ α : ℝ)
    (hExpEq : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp (Complex.I * (α : ℂ))) :
    ∃ k : ℤ, θ = α + 2 * Real.pi * (k : ℝ) := by
  rcases (Complex.exp_eq_exp_iff_exists_int).mp hExpEq with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hkIm : θ = α + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.mul_re, Complex.mul_im, mul_assoc, mul_comm, mul_left_comm,
      add_comm, add_left_comm, add_assoc, two_mul] using congrArg Complex.im hk
  calc
    θ = α + (k : ℝ) * (2 * Real.pi) := hkIm
    _ = α + 2 * Real.pi * (k : ℝ) := by ring
#print axioms recovered_44
alias «helperForProposition_4_7_5_angle_shift_of_exp_I_eq» := recovered_44

theorem recovered_45
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s ∧ ∃ k : ℤ, θ = α + 2 * Real.pi * (k : ℝ) := by
  first
  | exact _root_.Complex.polar_exp_eq
  | exact _root_.Complex.polar_exp_eq (r := r) (s := s) (θ := θ) (α := α) (hr := hr) (hs := hs) (hEq := hEq)
  | solve | apply _root_.Complex.polar_exp_eq <;> assumption
  | solve | symm; apply _root_.Complex.polar_exp_eq <;> assumption

#print axioms recovered_45
alias «complex_polar_exp_eq_iff» := recovered_45

lemma recovered_46
    (z : ℂ) (hz : z ≠ 0) :
    ∃ p : ℝ × ℝ,
      0 < p.1 ∧
      p.2 ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  refine ⟨(‖z‖, Complex.arg z), ?_⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have harg_mem_pi : Complex.arg z ∈ Set.Ioc (-Real.pi) Real.pi :=
    Complex.arg_mem_Ioc z
  have hpi : firstPositiveSineZero = Real.pi :=
    helperForProposition_4_7_4_firstPositiveSineZero_eq_pi
  have harg_mem : Complex.arg z ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero := by
    simpa [hpi] using harg_mem_pi
  have hz_eq : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
    simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I z).symm
  exact ⟨hnorm_pos, harg_mem, hz_eq⟩
#print axioms recovered_46
alias «helperForProposition_4_7_6_exists_polar_witness» := recovered_46

lemma recovered_47
    {θ α : ℝ} {k : ℤ}
    (hθ : θ ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hα : α ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hEq : θ = α + 2 * Real.pi * (k : ℝ)) :
    k = 0 := by
  have hpi : firstPositiveSineZero = Real.pi :=
    helperForProposition_4_7_4_firstPositiveSineZero_eq_pi
  have hθ_pi : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [hpi] using hθ
  have hα_pi : α ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [hpi] using hα
  rcases hθ_pi with ⟨hθ_lower, hθ_upper⟩
  rcases hα_pi with ⟨hα_lower, hα_upper⟩
  have hk_le : α + 2 * Real.pi * (k : ℝ) ≤ Real.pi := by
    simpa [hEq] using hθ_upper
  have hk_gt : -Real.pi < α + 2 * Real.pi * (k : ℝ) := by
    simpa [hEq] using hθ_lower
  have hk_lt_one : (k : ℝ) < 1 := by
    nlinarith [hα_lower, hk_le, Real.pi_pos]
  have hneg_one_lt_k : (-1 : ℝ) < (k : ℝ) := by
    nlinarith [hα_upper, hk_gt, Real.pi_pos]
  have hk_lt_one_int : k < 1 := by
    exact_mod_cast hk_lt_one
  have hk_gt_neg_one_int : (-1 : ℤ) < k := by
    exact_mod_cast hneg_one_lt_k
  have hk_nonpos : k ≤ 0 := by
    simpa using (Int.lt_add_one_iff.mp hk_lt_one_int)
  have hk_nonneg : 0 ≤ k := by
    have htmp : (-1 : ℤ) + 1 ≤ k := Int.add_one_le_iff.mpr hk_gt_neg_one_int
    simpa using htmp
  exact le_antisymm hk_nonpos hk_nonneg
#print axioms recovered_47
alias «helperForProposition_4_7_6_int_shift_zero_of_interval_bounds» := recovered_47

lemma recovered_48
    {z : ℂ} {r s θ α : ℝ}
    (hr : 0 < r)
    (hs : 0 < s)
    (hθ : θ ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hα : α ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero)
    (hEqR : z = (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))
    (hEqS : z = (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s ∧ θ = α := by
  have hEqRS : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
    calc
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) = z := by
        simpa using hEqR.symm
      _ = (s : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := hEqS
  rcases complex_polar_exp_eq_iff r s θ α hr hs hEqRS with ⟨hrs, hk⟩
  rcases hk with ⟨k, hkEq⟩
  have hk0 : k = 0 :=
    helperForProposition_4_7_6_int_shift_zero_of_interval_bounds hθ hα hkEq
  have hθα : θ = α := by
    simpa [hk0] using hkEq
  exact ⟨hrs, hθα⟩
#print axioms recovered_48
alias «helperForProposition_4_7_6_radius_angle_unique» := recovered_48

theorem recovered_49
    (z : ℂ) (hz : z ≠ 0) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧
      p.2 ∈ Set.Ioc (-firstPositiveSineZero) firstPositiveSineZero ∧
      z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  first
  | exact _root_.complex_existsUnique_polar_coordinates_Ioc
  | exact _root_.complex_existsUnique_polar_coordinates_Ioc (z := z) (hz := hz)
  | solve | apply _root_.complex_existsUnique_polar_coordinates_Ioc <;> assumption
  | solve | symm; apply _root_.complex_existsUnique_polar_coordinates_Ioc <;> assumption

#print axioms recovered_49
alias «complex_existsUnique_polar_coordinates_Ioc» := recovered_49

lemma recovered_50 (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  simpa [mul_comm] using (Complex.exp_mul_I (x : ℂ))
#print axioms recovered_50
alias «helperForTheorem_4_7_6_exp_I_mul_ofReal» := recovered_50

lemma recovered_51 (x : ℝ) :
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  have hmul : -Complex.I * (x : ℂ) = (-(x : ℂ)) * Complex.I := by
    ring
  rw [hmul]
  simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using (Complex.exp_mul_I (-(x : ℂ)))
#print axioms recovered_51
alias «helperForTheorem_4_7_6_exp_neg_I_mul_ofReal» := recovered_51

lemma recovered_52 (x : ℝ) :
    Real.cos x = Complex.re (Complex.exp (Complex.I * (x : ℂ))) ∧
    Real.sin x = Complex.im (Complex.exp (Complex.I * (x : ℂ))) := by
  constructor
  · simpa [mul_comm] using (Complex.exp_ofReal_mul_I_re x).symm
  · simpa [mul_comm] using (Complex.exp_ofReal_mul_I_im x).symm
#print axioms recovered_52
alias «helperForTheorem_4_7_6_re_im_of_exp_I_mul» := recovered_52

theorem recovered_53 (x : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) ∧
    Complex.exp (-Complex.I * (x : ℂ)) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) ∧
    Real.cos x = Complex.re (Complex.exp (Complex.I * (x : ℂ))) ∧
    Real.sin x = Complex.im (Complex.exp (Complex.I * (x : ℂ))) := by
  first
  | exact _root_.real_euler_formula_and_real_imag_parts
  | exact _root_.real_euler_formula_and_real_imag_parts (x := x)
  | solve | apply _root_.real_euler_formula_and_real_imag_parts <;> assumption
  | solve | symm; apply _root_.real_euler_formula_and_real_imag_parts <;> assumption

#print axioms recovered_53
alias «real_euler_formula_and_real_imag_parts» := recovered_53

lemma recovered_54 (θ : ℝ) :
    ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
  simpa [mul_comm] using (Complex.exp_mul_I (θ : ℂ)).symm
#print axioms recovered_54
alias «helperForProposition_4_7_7_base_as_exp» := recovered_54

lemma recovered_55 (θ : ℝ) (n : ℤ) :
    (n : ℂ) * (Complex.I * (θ : ℂ)) = Complex.I * (((n : ℝ) * θ : ℝ) : ℂ) := by
  norm_num [Int.cast_mul, mul_assoc, mul_left_comm, mul_comm]
#print axioms recovered_55
alias «helperForProposition_4_7_7_exp_int_argument_rewrite» := recovered_55

lemma recovered_56 (θ : ℝ) (n : ℤ) :
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) =
      Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
  calc
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n)
        = (Complex.exp (Complex.I * (θ : ℂ))) ^ n := by
          rw [helperForProposition_4_7_7_base_as_exp θ]
    _ = Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))) := by
          rw [← Complex.exp_int_mul (Complex.I * (θ : ℂ)) n]
    _ = Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
          rw [helperForProposition_4_7_7_exp_int_argument_rewrite θ n]
#print axioms recovered_56
alias «helperForProposition_4_7_7_power_as_exp_scaled» := recovered_56

lemma recovered_57 (θ : ℝ) (n : ℤ) :
    Real.cos ((n : ℝ) * θ) =
      Complex.re (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    Real.sin ((n : ℝ) * θ) =
      Complex.im (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) := by
  constructor
  · calc
      Real.cos ((n : ℝ) * θ)
          = Complex.re (Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ))) := by
              simpa [mul_comm] using (Complex.exp_ofReal_mul_I_re ((n : ℝ) * θ)).symm
      _ = Complex.re (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) := by
            rw [helperForProposition_4_7_7_power_as_exp_scaled θ n]
  · calc
      Real.sin ((n : ℝ) * θ)
          = Complex.im (Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ))) := by
              simpa [mul_comm] using (Complex.exp_ofReal_mul_I_im ((n : ℝ) * θ)).symm
      _ = Complex.im (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) := by
            rw [helperForProposition_4_7_7_power_as_exp_scaled θ n]
#print axioms recovered_57
alias «helperForProposition_4_7_7_re_im_from_power» := recovered_57

theorem recovered_58 (θ : ℝ) (n : ℤ) :
    Real.cos ((n : ℝ) * θ) =
      Complex.re (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    Real.sin ((n : ℝ) * θ) =
      Complex.im (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) ∧
    (((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ^ n) =
      (Real.cos ((n : ℝ) * θ) : ℂ) + Complex.I * (Real.sin ((n : ℝ) * θ) : ℂ) := by
  first
  | exact _root_.de_moivre_identities_integer_powers
  | exact _root_.de_moivre_identities_integer_powers (θ := θ) (n := n)
  | solve | apply _root_.de_moivre_identities_integer_powers <;> assumption
  | solve | symm; apply _root_.de_moivre_identities_integer_powers <;> assumption

#print axioms recovered_58
alias «de_moivre_identities_integer_powers» := recovered_58

lemma recovered_59 :
    Set.Nonempty {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0} ∧
    BddBelow {x : ℝ | x ∈ Set.Ioi (0 : ℝ) ∧ Real.sin x = 0} := by
  constructor
  · refine ⟨Real.pi, ?_⟩
    exact ⟨Real.pi_pos, Real.sin_pi⟩
  · refine ⟨0, ?_⟩
    intro y hy
    exact le_of_lt hy.1
#print axioms recovered_59
alias «helperForTheorem_4_7_7_positiveSineZeroSet_nonempty_bddBelow» := recovered_59

lemma recovered_60
    (y : ℝ) (hy_pos : 0 < y) (hy_sin : Real.sin y = 0) :
    Real.pi ≤ y := by
  first
  | exact _root_.Real.pi_le_of_pos_of_sin_eq_zero
  | exact _root_.Real.pi_le_of_pos_of_sin_eq_zero (y := y) (hy_pos := hy_pos) (hy_sin := hy_sin)
  | solve | apply _root_.Real.pi_le_of_pos_of_sin_eq_zero <;> assumption
  | solve | symm; apply _root_.Real.pi_le_of_pos_of_sin_eq_zero <;> assumption

#print axioms recovered_60
alias «helperForTheorem_4_7_7_pi_is_lower_bound_of_positive_sine_zeros» := recovered_60

lemma recovered_61 :
    firstPositiveSineZero = Real.pi := by
  first
  | exact _root_.helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  | solve | apply _root_.helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi <;> assumption
  | solve | symm; apply _root_.helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi <;> assumption

#print axioms recovered_61
alias «helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi» := recovered_61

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
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · simpa [hpi] using (Real.cos_add_pi x)
    · simpa [hpi] using (Real.sin_add_pi x)
  · intro x
    constructor
    · simpa [hpi] using (Real.cos_add_two_pi x)
    · simpa [hpi] using (Real.sin_add_two_pi x)
  · simpa [hpi] using (Real.cos_periodic)
  · simpa [hpi] using (Real.sin_periodic)
#print axioms recovered_62
alias «helperForTheorem_4_7_7_transport_antiperiodic_periodic» := recovered_62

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
  | solve | symm; apply _root_.real_sine_cosine_pi_antiperiodicity_and_two_pi_periodicity <;> assumption

#print axioms recovered_63
alias «real_sine_cosine_pi_antiperiodicity_and_two_pi_periodicity» := recovered_63

lemma recovered_64 :
    firstPositiveSineZero ≠ 0 := by
  first
  | exact _root_.helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero
  | solve | apply _root_.helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero <;> assumption
  | solve | symm; apply _root_.helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero <;> assumption

#print axioms recovered_64
alias «helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero» := recovered_64

lemma recovered_65 (x : ℝ) (n : ℤ) :
    x / firstPositiveSineZero = (n : ℝ) ↔ x = (n : ℝ) * Real.pi := by
  have hpi : firstPositiveSineZero = Real.pi :=
    helperForTheorem_4_7_7_firstPositiveSineZero_eq_pi
  constructor
  · intro hdiv
    have hmul : x = (n : ℝ) * firstPositiveSineZero := by
      exact (div_eq_iff helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero).mp hdiv
    calc
      x = (n : ℝ) * firstPositiveSineZero := hmul
      _ = (n : ℝ) * Real.pi := by rw [hpi]
  · intro hmulPi
    have hmul : x = (n : ℝ) * firstPositiveSineZero := by
      calc
        x = (n : ℝ) * Real.pi := hmulPi
        _ = (n : ℝ) * firstPositiveSineZero := by rw [hpi]
    exact (div_eq_iff helperForTheorem_4_7_8_firstPositiveSineZero_ne_zero).mpr hmul
#print axioms recovered_65
alias «helperForTheorem_4_7_8_div_eq_int_iff_mul_eq_int_pi» := recovered_65

lemma recovered_66 (x : ℝ) :
    (∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ)) ↔
      (∃ n : ℤ, x = (n : ℝ) * Real.pi) := by
  constructor
  · intro h
    rcases h with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    exact (helperForTheorem_4_7_8_div_eq_int_iff_mul_eq_int_pi x n).mp hn
  · intro h
    rcases h with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    exact (helperForTheorem_4_7_8_div_eq_int_iff_mul_eq_int_pi x n).mpr hn
#print axioms recovered_66
alias «helperForTheorem_4_7_8_exists_div_eq_int_iff_exists_mul_eq_int_pi» := recovered_66

theorem recovered_67 (x : ℝ) :
    Real.sin x = 0 ↔ ∃ n : ℤ, x / firstPositiveSineZero = (n : ℝ) := by
  first
  | exact _root_.real_sine_eq_zero_iff_div_firstPositiveSineZero_integer
  | exact _root_.real_sine_eq_zero_iff_div_firstPositiveSineZero_integer (x := x)
  | solve | apply _root_.real_sine_eq_zero_iff_div_firstPositiveSineZero_integer <;> assumption
  | solve | symm; apply _root_.real_sine_eq_zero_iff_div_firstPositiveSineZero_integer <;> assumption

#print axioms recovered_67
alias «real_sine_eq_zero_iff_div_firstPositiveSineZero_integer» := recovered_67
end Section07
end Chap04



end Recovery_F_fd9f55ed20bb70922a224335
