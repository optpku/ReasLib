import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section08
import ReasLib.Analysis.Convolution
import ReasLib.Analysis.Polynomial.Interval
import ReasLib.Analysis.Real.Support
import ReasLib.Analysis.SpecialFunctions.PolynomialExp
import ReasLib.Topology.Order.Interval
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_197fbd59c54b2657b99ee997

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



section Chap03
section Section08

open scoped Pointwise
open Filter

                                                                                      
                                                                                        
                                                                                    
                                                                     

def recovered_0 (a b : ℝ) (f : Set.Icc a b → ℝ) : Prop :=
  a ≤ b ∧ ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, f x = p.eval x.1

                                                                                 
                                                   

example : @recovered_0 = (by first | exact @_root_.IsPolynomialOn | (apply _root_.IsPolynomialOn <;> assumption) | (intros; apply _root_.IsPolynomialOn <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsPolynomialOn (a b : ℝ) (f : Set.Icc a b → ℝ) : Prop :=
  a ≤ b ∧ ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, f x = p.eval x.1

                                                                                 
                                                   

def recovered_1 (a b : ℝ) (f : Set.Icc a b → ℝ) (n : ℕ) : Prop :=
  a ≤ b ∧
    ∃ p : Polynomial ℝ,
      (∀ x : Set.Icc a b, f x = p.eval x.1) ∧ p.natDegree = n ∧ p.coeff n ≠ 0

                                                                   

example : @recovered_1 = (by first | exact @_root_.IsPolynomialDegreeOn | (apply _root_.IsPolynomialDegreeOn <;> assumption) | (intros; apply _root_.IsPolynomialDegreeOn <;> assumption)) := rfl
#print axioms recovered_1
abbrev IsPolynomialDegreeOn (a b : ℝ) (f : Set.Icc a b → ℝ) (n : ℕ) : Prop :=
  a ≤ b ∧
    ∃ p : Polynomial ℝ,
      (∀ x : Set.Icc a b, f x = p.eval x.1) ∧ p.natDegree = n ∧ p.coeff n ≠ 0

                                                                   

def recovered_2 : Set.Icc (1 : ℝ) 2 → ℝ :=
  fun x => 3 * x.1 ^ 4 + 2 * x.1 ^ 3 - 4 * x.1 + 5

                                                                                                

example : @recovered_2 = (by first | exact @_root_.examplePolynomialFunctionOnIcc | (apply _root_.examplePolynomialFunctionOnIcc <;> assumption) | (intros; apply _root_.examplePolynomialFunctionOnIcc <;> assumption)) := rfl
#print axioms recovered_2
abbrev examplePolynomialFunctionOnIcc : Set.Icc (1 : ℝ) 2 → ℝ :=
  fun x => 3 * x.1 ^ 4 + 2 * x.1 ^ 3 - 4 * x.1 + 5

                                                                                                

lemma recovered_3 (x : Set.Icc (1 : ℝ) 2) :
    examplePolynomialFunctionOnIcc x =
      (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).eval x.1 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_eval_witness")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_eval_witness") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_eval_witness") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_eval_witness") <;> assumption

#print axioms recovered_3
alias «helperForExample_3_8_2_eval_witness» := recovered_3

lemma recovered_4 :
    (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).natDegree = 4 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_natDegree_witness")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_natDegree_witness") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_natDegree_witness") <;> assumption

#print axioms recovered_4
alias «helperForExample_3_8_2_natDegree_witness» := recovered_4

lemma recovered_5 :
    (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).coeff 4 ≠ 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_coeff4_witness_ne_zero")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_coeff4_witness_ne_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForExample_3_8_2_coeff4_witness_ne_zero") <;> assumption

#print axioms recovered_5
alias «helperForExample_3_8_2_coeff4_witness_ne_zero» := recovered_5

theorem recovered_6 :
    IsPolynomialDegreeOn (1 : ℝ) 2 examplePolynomialFunctionOnIcc 4 := by
  first
  | exact _root_.example_3_8_2
  | solve | apply _root_.example_3_8_2 <;> assumption
  | solve | symm; apply _root_.example_3_8_2 <;> assumption

#print axioms recovered_6
alias «example_3_8_2» := recovered_6

def recovered_7 (a b : ℝ) :
    Set (BoundedContinuousFunction (Set.Icc a b) ℝ) :=
  {f | IsPolynomialOn a b f}

                                                                                           
                              

example : @recovered_7 = (by first | exact @_root_.polynomialFunctionsOnIcc | (apply _root_.polynomialFunctionsOnIcc <;> assumption) | (intros; apply _root_.polynomialFunctionsOnIcc <;> assumption)) := rfl
#print axioms recovered_7
abbrev polynomialFunctionsOnIcc (a b : ℝ) :
    Set (BoundedContinuousFunction (Set.Icc a b) ℝ) :=
  {f | IsPolynomialOn a b f}

                                                                                           
                              

lemma recovered_8
    (a b : ℝ) (h : a ≤ b) (p : Polynomial ℝ) :
    BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b)) ∈
      polynomialFunctionsOnIcc a b := by
  first
  | exact _root_.polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc
  | exact _root_.polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc (a := a) (b := b) (h := h) (p := p)
  | solve | apply _root_.polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc <;> assumption
  | solve | symm; apply _root_.polynomial_mkOfCompact_mem_polynomialFunctionsOnIcc <;> assumption

#print axioms recovered_8
alias «helperForText_3_8_1_polynomial_bcf_mem» := recovered_8

lemma recovered_9
    (a b ε : ℝ) (f : BoundedContinuousFunction (Set.Icc a b) ℝ) (p : Polynomial ℝ)
    (hnorm : ‖p.toContinuousMapOn (Set.Icc a b) - f.toContinuousMap‖ < ε) :
    dist (BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b))) f < ε := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_dist_mkOfCompact_lt")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_dist_mkOfCompact_lt") (a := a) (b := b) (ε := ε) (f := f) (p := p) (hnorm := hnorm)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_dist_mkOfCompact_lt") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_dist_mkOfCompact_lt") <;> assumption

#print axioms recovered_9
alias «helperForText_3_8_1_dist_mkOfCompact_lt» := recovered_9

lemma recovered_10
    (a b : ℝ) (h : a ≤ b) (f : BoundedContinuousFunction (Set.Icc a b) ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ polynomialFunctionsOnIcc a b, dist g f < ε := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_exists_polynomial_in_ball")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_exists_polynomial_in_ball") (a := a) (b := b) (h := h) (f := f) (ε := ε) (hε := hε)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_exists_polynomial_in_ball") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_1_exists_polynomial_in_ball") <;> assumption

#print axioms recovered_10
alias «helperForText_3_8_1_exists_polynomial_in_ball» := recovered_10

theorem recovered_11
    (a b : ℝ) (h : a ≤ b) :
    Dense (polynomialFunctionsOnIcc a b) := by
  first
  | exact _root_.polynomialFunctionsOnIcc_dense
  | exact _root_.polynomialFunctionsOnIcc_dense (a := a) (b := b) (h := h)
  | solve | apply _root_.polynomialFunctionsOnIcc_dense <;> assumption
  | solve | symm; apply _root_.polynomialFunctionsOnIcc_dense <;> assumption

#print axioms recovered_11
alias «polynomialFunctionsOnIcc_dense» := recovered_11

lemma recovered_12
    (p : Polynomial ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp x / 2 ≤ |Real.exp x - p.eval x| := by
  first
  | exact _root_.Polynomial.eventually_half_exp_le_abs_exp_sub_eval
  | exact _root_.Polynomial.eventually_half_exp_le_abs_exp_sub_eval (p := p)
  | solve | apply _root_.Polynomial.eventually_half_exp_le_abs_exp_sub_eval <;> assumption
  | solve | symm; apply _root_.Polynomial.eventually_half_exp_le_abs_exp_sub_eval <;> assumption

#print axioms recovered_12
alias «helperForText_3_8_2_eventually_halfExp_le_absDiff» := recovered_12

lemma recovered_13
    (p : Polynomial ℝ) (M : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, M < |Real.exp x - p.eval x| := by
  first
  | exact _root_.Polynomial.eventually_lt_abs_exp_sub_eval
  | exact _root_.Polynomial.eventually_lt_abs_exp_sub_eval (p := p) (M := M)
  | solve | apply _root_.Polynomial.eventually_lt_abs_exp_sub_eval <;> assumption
  | solve | symm; apply _root_.Polynomial.eventually_lt_abs_exp_sub_eval <;> assumption

#print axioms recovered_13
alias «helperForText_3_8_2_eventually_gt_anyBound_absDiff» := recovered_13

lemma recovered_14
    (p : Polynomial ℝ) :
    (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤ := by
  first
  | exact _root_.Polynomial.iSup_abs_exp_sub_eval_eq_top
  | exact _root_.Polynomial.iSup_abs_exp_sub_eval_eq_top (p := p)
  | solve | apply _root_.Polynomial.iSup_abs_exp_sub_eval_eq_top <;> assumption
  | solve | symm; apply _root_.Polynomial.iSup_abs_exp_sub_eval_eq_top <;> assumption

#print axioms recovered_14
alias «helperForText_3_8_2_iSup_eq_top_absDiff» := recovered_14

lemma recovered_15
    (p : ℕ → Polynomial ℝ)
    (hConv : TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop) :
    ∃ N : ℕ, ∀ x : ℝ, |Real.exp x - (p N).eval x| < 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound") (p := p) (hConv := hConv)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound") <;> assumption

#print axioms recovered_15
alias «helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound» := recovered_15

theorem recovered_16 :
    (∀ p : Polynomial ℝ,
      (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤) ∧
    ¬ ∃ p : ℕ → Polynomial ℝ,
        TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop := by
  first
  | exact _root_.Polynomial.failure_uniform_approximation_exp
  | solve | apply _root_.Polynomial.failure_uniform_approximation_exp <;> assumption
  | solve | symm; apply _root_.Polynomial.failure_uniform_approximation_exp <;> assumption

#print axioms recovered_16
alias «failure_uniform_polynomial_approximation_real_exp» := recovered_16

lemma recovered_17
    (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ,
      ‖p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ))‖ < ε := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_polynomial_near_bundled_map")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_polynomial_near_bundled_map") (a := a) (b := b) (ε := ε) (f := f) (hf := hf) (hε := hε)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_polynomial_near_bundled_map") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_polynomial_near_bundled_map") <;> assumption

#print axioms recovered_17
alias «helperForTheorem_3_11_polynomial_near_bundled_map» := recovered_17

lemma recovered_18
    (a b ε : ℝ) (F G : C(Set.Icc a b, ℝ))
    (hFG : ‖F - G‖ < ε) :
    ∀ x : Set.Icc a b, |F x - G x| < ε := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_pointwise_lt_of_supnorm_lt")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_pointwise_lt_of_supnorm_lt") (a := a) (b := b) (ε := ε) (F := F) (G := G) (hFG := hFG)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_pointwise_lt_of_supnorm_lt") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_pointwise_lt_of_supnorm_lt") <;> assumption

#print axioms recovered_18
alias «helperForTheorem_3_11_pointwise_lt_of_supnorm_lt» := recovered_18

lemma recovered_19
    (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f)
    (p : Polynomial ℝ)
    (hpoint :
      ∀ x : Set.Icc a b,
        |(p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ)) ) x| < ε) :
    ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_eval_form_and_weakening")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_eval_form_and_weakening") (a := a) (b := b) (ε := ε) (f := f) (hf := hf) (p := p) (hpoint := hpoint)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_eval_form_and_weakening") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_11_eval_form_and_weakening") <;> assumption

#print axioms recovered_19
alias «helperForTheorem_3_11_eval_form_and_weakening» := recovered_19

theorem recovered_20
    (a b : ℝ) (h : a < b) (f : Set.Icc a b → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε := by
  first
  | exact _root_.weierstrassApproximationOnIcc
  | exact _root_.weierstrassApproximationOnIcc (a := a) (b := b) (h := h) (f := f) (hf := hf)
  | solve | apply _root_.weierstrassApproximationOnIcc <;> assumption
  | solve | symm; apply _root_.weierstrassApproximationOnIcc <;> assumption

#print axioms recovered_20
alias «weierstrassApproximationOnIcc» := recovered_20

def recovered_21 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  a ≤ b ∧ ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0

                                                                                     
                 

example : @recovered_21 = (by first | exact @_root_.IsSupportedOnIcc | (apply _root_.IsSupportedOnIcc <;> assumption) | (intros; apply _root_.IsSupportedOnIcc <;> assumption)) := rfl
#print axioms recovered_21
abbrev IsSupportedOnIcc (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  a ≤ b ∧ ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0

                                                                                     
                 

lemma recovered_22
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 => f x.1) := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_restrict_continuousOnIcc01")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_restrict_continuousOnIcc01") (f := f) (hf := hf)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_restrict_continuousOnIcc01") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_restrict_continuousOnIcc01") <;> assumption

#print axioms recovered_22
alias «helperForTheorem_3_12_restrict_continuousOnIcc01» := recovered_22

lemma recovered_23
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ,
      ∀ x : Set.Icc (0 : ℝ) 1,
        |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| ≤ ε := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_exists_polynomial_onIcc01")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_exists_polynomial_onIcc01") (f := f) (hf := hf)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_exists_polynomial_onIcc01") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_exists_polynomial_onIcc01") <;> assumption

#print axioms recovered_23
alias «helperForTheorem_3_12_exists_polynomial_onIcc01» := recovered_23

lemma recovered_24
    (f : ℝ → ℝ) (p : Polynomial ℝ) (x : Set.Icc (0 : ℝ) 1) :
    |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| = |p.eval x.1 - f x.1| := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_rewrite_restricted_value")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_rewrite_restricted_value") (f := f) (p := p) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_rewrite_restricted_value") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForTheorem_3_12_rewrite_restricted_value") <;> assumption

#print axioms recovered_24
alias «helperForTheorem_3_12_rewrite_restricted_value» := recovered_24

theorem recovered_25
    (f : ℝ → ℝ) (hf : Continuous f) (hfs : IsSupportedOnIcc 0 1 f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x.1| ≤ ε := by
  first
  | exact _root_.weierstrassApproximation_supportedOnIcc01
  | exact _root_.weierstrassApproximation_supportedOnIcc01 (f := f) (hf := hf) (hfs := hfs)
  | solve | apply _root_.weierstrassApproximation_supportedOnIcc01 <;> assumption
  | solve | symm; apply _root_.weierstrassApproximation_supportedOnIcc01 <;> assumption

#print axioms recovered_25
alias «weierstrassApproximation_supportedOnIcc01» := recovered_25

def recovered_26 (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, IsSupportedOnIcc a b f

                                                                                     
                         

theorem recovered_owner_equation_26 (f : ℝ → ℝ) : recovered_26 (f := f) = (_root_.HasCompactSupport f) := by
  apply propext
  constructor
  · rintro ⟨a,b,hab,hzero⟩
    exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((Function.support_subset_iff').2 hzero)
  · intro hf
    obtain ⟨R,hR,hbound⟩ := hf.isCompact.isBounded.exists_pos_norm_le
    refine ⟨-R,R,by linarith,?_⟩
    intro x hx
    by_contra hne
    have h := hbound x (subset_tsupport f hne)
    apply hx
    simpa only [Set.mem_Icc] using abs_le.mp (by simpa only [Real.norm_eq_abs] using h)
#print axioms recovered_owner_equation_26
#print axioms recovered_26
abbrev IsCompactlySupported (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, IsSupportedOnIcc a b f

                                                                                     
                         

noncomputable def recovered_27 (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, f x

                                                                                        

theorem recovered_owner_equation_27 (a b : ℝ) (f : ℝ → ℝ) : recovered_27 (a := a) (b := b) (f := f) = (_root_.intervalIntegral f a b MeasureTheory.volume) := by rfl
#print axioms recovered_owner_equation_27
#print axioms recovered_27
noncomputable abbrev compactSupportIntegral (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, f x

                                                                                        

lemma recovered_28
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    f a = 0 := by
  first
  | exact _root_.IsSupportedOnIcc.eq_zero_left
  | exact _root_.IsSupportedOnIcc.eq_zero_left (f := f) (hf := hf) (a := a) (b := b) (hab := hab)
  | solve | apply _root_.IsSupportedOnIcc.eq_zero_left <;> assumption
  | solve | symm; apply _root_.IsSupportedOnIcc.eq_zero_left <;> assumption

#print axioms recovered_28
alias «helperForLemma_3_1_leftEndpoint_zero_of_supported» := recovered_28

lemma recovered_29
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    f b = 0 := by
  first
  | exact _root_.IsSupportedOnIcc.eq_zero_right
  | exact _root_.IsSupportedOnIcc.eq_zero_right (f := f) (hf := hf) (a := a) (b := b) (hab := hab)
  | solve | apply _root_.IsSupportedOnIcc.eq_zero_right <;> assumption
  | solve | symm; apply _root_.IsSupportedOnIcc.eq_zero_right <;> assumption

#print axioms recovered_29
alias «helperForLemma_3_1_rightEndpoint_zero_of_supported» := recovered_29

lemma recovered_30
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    Function.support f ⊆ Set.Ioc a b := by
  first
  | exact _root_.IsSupportedOnIcc.support_subset_Ioc
  | exact _root_.IsSupportedOnIcc.support_subset_Ioc (f := f) (hf := hf) (a := a) (b := b) (hab := hab)
  | solve | apply _root_.IsSupportedOnIcc.support_subset_Ioc <;> assumption
  | solve | symm; apply _root_.IsSupportedOnIcc.support_subset_Ioc <;> assumption

#print axioms recovered_30
alias «helperForLemma_3_1_support_subset_Ioc_of_supported» := recovered_30

lemma recovered_31
    (f : ℝ → ℝ) (hf : Continuous f) (a b c d : ℝ)
    (hab : IsSupportedOnIcc a b f) (hcd : IsSupportedOnIcc c d f) :
    ∫ x in a..b, f x = ∫ x in c..d, f x := by
  first
  | exact _root_.integral_eq_of_supported_on_two_Icc
  | exact _root_.integral_eq_of_supported_on_two_Icc (f := f) (hf := hf) (a := a) (b := b) (c := c) (d := d) (hab := hab) (hcd := hcd)
  | solve | apply _root_.integral_eq_of_supported_on_two_Icc <;> assumption
  | solve | symm; apply _root_.integral_eq_of_supported_on_two_Icc <;> assumption

#print axioms recovered_31
alias «integral_eq_of_supported_on_two_Icc» := recovered_31

def recovered_32 (ε δ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧
    IsSupportedOnIcc (-1) 1 f ∧
    (∀ x : ℝ, 0 ≤ f x) ∧
    Continuous f ∧
    (∫ x, f x) = 1 ∧
    ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 → |f x| ≤ ε

                                                                               
                                                                        
                                                                                
                                                     

example : @recovered_32 = (by first | exact @_root_.IsApproximationToIdentity | (apply _root_.IsApproximationToIdentity <;> assumption) | (intros; apply _root_.IsApproximationToIdentity <;> assumption)) := rfl
#print axioms recovered_32
abbrev IsApproximationToIdentity (ε δ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧
    IsSupportedOnIcc (-1) 1 f ∧
    (∀ x : ℝ, 0 ≤ f x) ∧
    Continuous f ∧
    (∫ x, f x) = 1 ∧
    ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 → |f x| ≤ ε

                                                                               
                                                                        
                                                                                
                                                     

lemma recovered_33
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ,
      x ∈ Set.Icc (-1 : ℝ) (-δ) ∪ Set.Icc δ 1 → |p.eval x - x| ≤ ε := by
  first
  | exact _root_.exists_polynomial_approximate_identity
  | exact _root_.exists_polynomial_approximate_identity (ε := ε) (δ := δ) (hε := hε) (hδ := hδ) (hδ' := hδ')
  | solve | apply _root_.exists_polynomial_approximate_identity <;> assumption
  | solve | symm; apply _root_.exists_polynomial_approximate_identity <;> assumption

#print axioms recovered_33
alias «exists_polynomial_approximate_identity» := recovered_33

noncomputable def recovered_34
    (f g : {f : ℝ → ℝ // Continuous f ∧ IsCompactlySupported f}) : ℝ → ℝ :=
  fun x => ∫ y, f.1 y * g.1 (x - y)

                                                                                       

theorem recovered_owner_equation_34 (f g : {f : ℝ → ℝ // Continuous f ∧ IsCompactlySupported f}) : recovered_34 (f := f) (g := g) = (_root_.MeasureTheory.convolution f.1 g.1 (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) := by rfl
#print axioms recovered_owner_equation_34
#print axioms recovered_34
noncomputable abbrev realConvolution
    (f g : {f : ℝ → ℝ // Continuous f ∧ IsCompactlySupported f}) : ℝ → ℝ :=
  fun x => ∫ y, f.1 y * g.1 (x - y)

                                                                                       

noncomputable def recovered_35 (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t, f (x - t) * g t

                                                                            
                                                                                   
                                                                                    
                                                                           
                                                  

theorem recovered_owner_equation_35 (f g : ℝ → ℝ) : recovered_35 (f := f) (g := g) = (_root_.MeasureTheory.convolution g f (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) := by funext x; simp [recovered_35, MeasureTheory.convolution, mul_comm]
#print axioms recovered_owner_equation_35
#print axioms recovered_35
noncomputable abbrev realConvolutionFun (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t, f (x - t) * g t

                                                                            
                                                                                   
                                                                                    
                                                                           
                                                  

lemma recovered_36
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfs : IsSupportedOnIcc 0 1 f) (hgs : IsSupportedOnIcc (-1) 1 g)
    (hgp : ∃ n : ℕ, ∃ p : Polynomial ℝ,
      p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = p.eval x) :
    ∃ n : ℕ, ∃ q : Polynomial ℝ,
      q.natDegree ≤ n ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, realConvolutionFun f g x = q.eval x := by
  have _hgs : IsSupportedOnIcc (-1) 1 g := hgs
  rcases hgp with ⟨_n, p, _hpdeg, hpIcc⟩
  have hkernel_poly :
      ∀ r : Polynomial ℝ, ∃ q : Polynomial ℝ,
        ∀ x : ℝ, (∫ t in (0 : ℝ)..1, f t * r.eval (x - t)) = q.eval x := by
    intro r
    refine Polynomial.induction_on' r ?_ ?_
    · intro r₁ r₂ hr₁ hr₂
      rcases hr₁ with ⟨q₁, hq₁⟩
      rcases hr₂ with ⟨q₂, hq₂⟩
      refine ⟨q₁ + q₂, ?_⟩
      intro x
      have hInt₁ :
          IntervalIntegrable (fun t : ℝ => f t * r₁.eval (x - t))
            MeasureTheory.MeasureSpace.volume 0 1 := by
        exact (hf.mul (r₁.continuous.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
      have hInt₂ :
          IntervalIntegrable (fun t : ℝ => f t * r₂.eval (x - t))
            MeasureTheory.MeasureSpace.volume 0 1 := by
        exact (hf.mul (r₂.continuous.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 1
      calc
        (∫ t in (0 : ℝ)..1, f t * (r₁ + r₂).eval (x - t))
            = ∫ t in (0 : ℝ)..1, (f t * r₁.eval (x - t)) + (f t * r₂.eval (x - t)) := by
              apply intervalIntegral.integral_congr_ae
              exact Filter.Eventually.of_forall (fun t _ => by
                simp [Polynomial.eval_add, mul_add])
        _ = (∫ t in (0 : ℝ)..1, f t * r₁.eval (x - t)) +
              (∫ t in (0 : ℝ)..1, f t * r₂.eval (x - t)) :=
              intervalIntegral.integral_add hInt₁ hInt₂
        _ = q₁.eval x + q₂.eval x := by rw [hq₁ x, hq₂ x]
        _ = (q₁ + q₂).eval x := by simp [Polynomial.eval_add]
    · intro m a
      let q : Polynomial ℝ :=
        (Finset.range (m + 1)).sum (fun k =>
          Polynomial.monomial k
            (a * ((-1 : ℝ) ^ (k + m) * (Nat.choose m k : ℝ) *
              (∫ t in (0 : ℝ)..1, f t * t ^ (m - k)))) )
      refine ⟨q, ?_⟩
      intro x
      have hIntegrableTerm :
          ∀ k ∈ Finset.range (m + 1),
            IntervalIntegrable
              (fun t : ℝ =>
                (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                  (f t * t ^ (m - k)))
              MeasureTheory.MeasureSpace.volume 0 1 := by
        intro k hk
        have hcont :
            Continuous
              (fun t : ℝ =>
                (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                  (f t * t ^ (m - k))) := by
          exact continuous_const.mul (hf.mul (continuous_id.pow (m - k)))
        exact hcont.intervalIntegrable 0 1
      have hExpand :
          (∫ t in (0 : ℝ)..1, f t * (a * (x - t) ^ m))
            = (Finset.range (m + 1)).sum (fun k =>
                (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                  (∫ t in (0 : ℝ)..1, f t * t ^ (m - k))) := by
        calc
          (∫ t in (0 : ℝ)..1, f t * (a * (x - t) ^ m))
              = ∫ t in (0 : ℝ)..1,
                  (Finset.range (m + 1)).sum (fun k =>
                    (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                      (f t * t ^ (m - k))) := by
                apply intervalIntegral.integral_congr_ae
                exact Filter.Eventually.of_forall (fun t _ => by
                  rw [sub_pow]
                  calc
                    f t * (a * ∑ m_1 ∈ Finset.range (m + 1),
                      (-1 : ℝ) ^ (m_1 + m) * x ^ m_1 * t ^ (m - m_1) * (Nat.choose m m_1 : ℝ))
                        = (f t * a) *
                            (∑ m_1 ∈ Finset.range (m + 1),
                              (-1 : ℝ) ^ (m_1 + m) * x ^ m_1 * t ^ (m - m_1) *
                                (Nat.choose m m_1 : ℝ)) := by
                            ac_rfl
                    _ = (Finset.range (m + 1)).sum (fun k =>
                          (f t * a) *
                            ((-1 : ℝ) ^ (k + m) * x ^ k * t ^ (m - k) *
                              (Nat.choose m k : ℝ))) := by
                          rw [Finset.mul_sum]
                    _ = (Finset.range (m + 1)).sum (fun k =>
                          f t *
                            (a * ((-1 : ℝ) ^ (k + m) * x ^ k * t ^ (m - k) *
                              (Nat.choose m k : ℝ)))) := by
                          refine Finset.sum_congr rfl ?_
                          intro k hk
                          ac_rfl
                    _ = (Finset.range (m + 1)).sum (fun k =>
                          (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                            (f t * t ^ (m - k))) := by
                          refine Finset.sum_congr rfl ?_
                          intro k hk
                          ac_rfl)
          _ = (Finset.range (m + 1)).sum (fun k =>
                ∫ t in (0 : ℝ)..1,
                  (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                    (f t * t ^ (m - k))) :=
                intervalIntegral.integral_finset_sum hIntegrableTerm
          _ = (Finset.range (m + 1)).sum (fun k =>
                (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                  (∫ t in (0 : ℝ)..1, f t * t ^ (m - k))) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                simp [intervalIntegral.integral_const_mul]
      calc
        (∫ t in (0 : ℝ)..1, f t * (Polynomial.monomial m a).eval (x - t))
            = ∫ t in (0 : ℝ)..1, f t * (a * (x - t) ^ m) := by
                simp [Polynomial.eval_monomial]
        _ = (Finset.range (m + 1)).sum (fun k =>
              (a * ((-1 : ℝ) ^ (k + m) * x ^ k * (Nat.choose m k : ℝ))) *
                (∫ t in (0 : ℝ)..1, f t * t ^ (m - k))) := hExpand
        _ = (Finset.range (m + 1)).sum (fun k =>
              (a * ((-1 : ℝ) ^ (k + m) * (Nat.choose m k : ℝ) *
                (∫ t in (0 : ℝ)..1, f t * t ^ (m - k)))) * x ^ k) := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              ac_rfl
        _ = q.eval x := by
              symm
              simpa [q, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  have hrewrite :
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        realConvolutionFun f g x = ∫ t in (0 : ℝ)..1, f t * p.eval (x - t) := by
    intro x hx
    have hswap :
        (∫ t, f (x - t) * g t) = ∫ t, f t * g (x - t) := by
      calc
        (∫ t, f (x - t) * g t)
            = MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ)
                MeasureTheory.MeasureSpace.volume x := by
              simpa using
                (MeasureTheory.convolution_mul_swap
                  (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ))
                  (f := f) (g := g) (x := x)).symm
        _ = ∫ t, f t * g (x - t) := by
              simpa [MeasureTheory.convolution_def]
    have hsupp_f : Function.support f ⊆ Set.Ioc (0 : ℝ) 1 :=
      helperForLemma_3_1_support_subset_Ioc_of_supported hf hfs
    have hsupp_integrand : Function.support (fun t : ℝ => f t * g (x - t)) ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Subset.trans (Function.support_mul_subset_left (f := f) (g := fun t => g (x - t))) hsupp_f
    calc
      realConvolutionFun f g x = ∫ t, f (x - t) * g t := rfl
      _ = ∫ t, f t * g (x - t) := hswap
      _ = ∫ t in (0 : ℝ)..1, f t * g (x - t) :=
        (intervalIntegral.integral_eq_integral_of_support_subset hsupp_integrand).symm
      _ = ∫ t in (0 : ℝ)..1, f t * p.eval (x - t) := by
        apply intervalIntegral.integral_congr_ae
        exact Filter.Eventually.of_forall (fun t ht => by
          have h01 : (0 : ℝ) ≤ 1 := by norm_num
          have htIoc : t ∈ Set.Ioc (0 : ℝ) 1 := by
            simpa [Set.uIoc_of_le h01] using ht
          have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt htIoc.1, htIoc.2⟩
          have hxt : x - t ∈ Set.Icc (-1 : ℝ) 1 := by
            constructor
            · linarith [hx.1, htIcc.2]
            · linarith [hx.2, htIcc.1]
          rw [hpIcc (x - t) hxt])
  rcases hkernel_poly p with ⟨q, hq⟩
  refine ⟨q.natDegree, q, le_rfl, ?_⟩
  intro x hx
  calc
    realConvolutionFun f g x = ∫ t in (0 : ℝ)..1, f t * p.eval (x - t) := hrewrite x hx
    _ = q.eval x := hq x
#print axioms recovered_36
alias «convolution_polynomial_on_Icc» := recovered_36

lemma recovered_37
    (f g : ℝ → ℝ) (hf : Continuous f) (hfs : IsSupportedOnIcc 0 1 f)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ x : ℝ, |f x| ≤ M)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1)
    (hmod : ∀ x y : ℝ, |x - y| < δ → |f x - f y| < ε)
    (hg_integrable : MeasureTheory.Integrable g)
    (hg_one : ∫ t, g t = 1)
    (hg_nonneg : ∀ t : ℝ, 0 ≤ g t)
    (hg_tail : ∫ t in {t : ℝ | |t| ≥ δ}, |g t| < ε) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |realConvolutionFun f g x - f x| ≤ (1 + 4 * M) * ε := by
  intro x hx
  let s : Set ℝ := {t : ℝ | |t| < δ}
  let h : ℝ → ℝ := fun t => (f (x - t) - f x) * g t
  have hs_meas : MeasurableSet s := by
    simpa [s] using (isOpen_lt continuous_abs continuous_const).measurableSet
  have hε_nonneg : 0 ≤ ε := le_of_lt hε
  have h2M_nonneg : 0 ≤ 2 * M := by nlinarith [hM]
  have h_abs_diff_bound : ∀ t : ℝ, |f (x - t) - f x| ≤ 2 * M := by
    intro t
    calc
      |f (x - t) - f x| ≤ |f (x - t)| + |f x| := abs_sub _ _
      _ ≤ M + M := add_le_add (hbound (x - t)) (hbound x)
      _ = 2 * M := by ring
  have h_rewrite_error :
      realConvolutionFun f g x - f x = ∫ t, h t := by
    have h_int_shift : MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t) := by
      refine MeasureTheory.Integrable.bdd_mul (c := M) hg_integrable
        (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun t => by
        simpa [Real.norm_eq_abs] using hbound (x - t))
    have h_int_const : MeasureTheory.Integrable (fun t : ℝ => f x * g t) :=
      hg_integrable.const_mul (f x)
    have hfx_eq_integral : f x = ∫ t, f x * g t := by
      calc
        f x = f x * 1 := by ring
        _ = f x * ∫ t, g t := by rw [hg_one]
        _ = ∫ t, f x * g t := by
              symm
              simpa using (MeasureTheory.integral_const_mul (f x) g)
    have h_sub_rewrite :
        realConvolutionFun f g x - f x =
          ∫ t, (f (x - t) * g t - f x * g t) := by
      calc
        realConvolutionFun f g x - f x
            = (∫ t, f (x - t) * g t) - f x := by
                rw [realConvolutionFun]
        _ = (∫ t, f (x - t) * g t) - (∫ t, f x * g t) := by rw [← hfx_eq_integral]
        _ = ∫ t, (f (x - t) * g t - f x * g t) := by
              symm
              exact MeasureTheory.integral_sub h_int_shift h_int_const
    calc
      realConvolutionFun f g x - f x
          = ∫ t, (f (x - t) * g t - f x * g t) := h_sub_rewrite
      _ = ∫ t, h t := by
            apply MeasureTheory.integral_congr_ae
            exact Filter.Eventually.of_forall (fun t => by
              change f (x - t) * g t - f x * g t = (f (x - t) - f x) * g t
              ring)
  have h_integrable_h : MeasureTheory.Integrable h := by
    have h_int_shift : MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t) := by
      refine MeasureTheory.Integrable.bdd_mul (c := M) hg_integrable
        (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall (fun t => by
        simpa [Real.norm_eq_abs] using hbound (x - t))
    have h_int_const : MeasureTheory.Integrable (fun t : ℝ => f x * g t) :=
      hg_integrable.const_mul (f x)
    have h_int_sub : MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t - f x * g t) :=
      h_int_shift.sub h_int_const
    refine h_int_sub.congr ?_
    exact Filter.Eventually.of_forall (fun t => by
      change f (x - t) * g t - f x * g t = (f (x - t) - f x) * g t
      ring)
  have h_near_ae :
      ∀ᵐ t ∂MeasureTheory.MeasureSpace.volume.restrict s, |h t| ≤ ε * |g t| := by
    rw [MeasureTheory.ae_restrict_iff' hs_meas]
    exact Filter.Eventually.of_forall (fun t ht => by
      have hdist : |(x - t) - x| < δ := by
        simpa [abs_neg, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using ht
      have hmod_xt : |f (x - t) - f x| < ε := hmod (x - t) x hdist
      have hgt_nonneg : 0 ≤ |g t| := abs_nonneg (g t)
      calc
        |h t| = |f (x - t) - f x| * |g t| := by simp [h, abs_mul]
        _ ≤ ε * |g t| :=
          mul_le_mul_of_nonneg_right (le_of_lt hmod_xt) hgt_nonneg)
  have h_far_ae :
      ∀ᵐ t ∂MeasureTheory.MeasureSpace.volume.restrict sᶜ, |h t| ≤ (2 * M) * |g t| := by
    rw [MeasureTheory.ae_restrict_iff' hs_meas.compl]
    exact Filter.Eventually.of_forall (fun t ht => by
      have hδ_le : δ ≤ |t| := le_of_not_gt ht
      have hgt_nonneg : 0 ≤ |g t| := abs_nonneg (g t)
      calc
        |h t| = |f (x - t) - f x| * |g t| := by simp [h, abs_mul]
        _ ≤ (2 * M) * |g t| :=
          mul_le_mul_of_nonneg_right (h_abs_diff_bound t) hgt_nonneg)
  have h_integrable_abs_h : MeasureTheory.Integrable (fun t => |h t|) := h_integrable_h.norm
  have h_integrable_abs_h_s :
      MeasureTheory.Integrable (fun t => |h t|)
        (MeasureTheory.MeasureSpace.volume.restrict s) :=
    h_integrable_abs_h.mono_measure MeasureTheory.Measure.restrict_le_self
  have h_integrable_abs_h_sc :
      MeasureTheory.Integrable (fun t => |h t|)
        (MeasureTheory.MeasureSpace.volume.restrict sᶜ) :=
    h_integrable_abs_h.mono_measure MeasureTheory.Measure.restrict_le_self
  have h_integrable_eps_abs_g_s :
      MeasureTheory.Integrable (fun t => ε * |g t|)
        (MeasureTheory.MeasureSpace.volume.restrict s) :=
    (hg_integrable.norm.const_mul ε).mono_measure MeasureTheory.Measure.restrict_le_self
  have h_integrable_2M_abs_g_sc :
      MeasureTheory.Integrable (fun t => (2 * M) * |g t|)
        (MeasureTheory.MeasureSpace.volume.restrict sᶜ) :=
    (hg_integrable.norm.const_mul (2 * M)).mono_measure MeasureTheory.Measure.restrict_le_self
  have h_near_int_le :
      ∫ t in s, |h t| ≤ ε * ∫ t in s, |g t| := by
    calc
      ∫ t in s, |h t| ≤ ∫ t in s, ε * |g t| :=
        MeasureTheory.integral_mono_ae h_integrable_abs_h_s h_integrable_eps_abs_g_s h_near_ae
      _ = ε * ∫ t in s, |g t| := by
            simpa using
              (MeasureTheory.integral_const_mul ε (fun t : ℝ => |g t|)
                (μ := MeasureTheory.MeasureSpace.volume.restrict s))
  have h_far_int_le :
      ∫ t in sᶜ, |h t| ≤ (2 * M) * ∫ t in sᶜ, |g t| := by
    calc
      ∫ t in sᶜ, |h t| ≤ ∫ t in sᶜ, (2 * M) * |g t| :=
        MeasureTheory.integral_mono_ae h_integrable_abs_h_sc h_integrable_2M_abs_g_sc h_far_ae
      _ = (2 * M) * ∫ t in sᶜ, |g t| := by
            simpa using
              (MeasureTheory.integral_const_mul (2 * M) (fun t : ℝ => |g t|)
                (μ := MeasureTheory.MeasureSpace.volume.restrict sᶜ))
  have h_split_abs :
      (∫ t, |h t| ∂MeasureTheory.MeasureSpace.volume) =
        (∫ t in s, |h t| ∂MeasureTheory.MeasureSpace.volume) +
          (∫ t in sᶜ, |h t| ∂MeasureTheory.MeasureSpace.volume) := by
    simpa using (MeasureTheory.integral_add_compl hs_meas h_integrable_abs_h).symm
  have h_abs_g_eq_one : ∫ t, |g t| = 1 := by
    calc
      ∫ t, |g t| = ∫ t, g t := by
        apply MeasureTheory.integral_congr_ae
        exact Filter.Eventually.of_forall (fun t => by
          simp [abs_of_nonneg (hg_nonneg t)])
      _ = 1 := hg_one
  have h_near_mass_le_one : ∫ t in s, |g t| ≤ 1 := by
    have h_nonneg_abs_g : 0 ≤ᵐ[MeasureTheory.MeasureSpace.volume] fun t : ℝ => |g t| :=
      Filter.Eventually.of_forall (fun t => abs_nonneg (g t))
    have h_le_total :
        ∫ t in s, |g t| ≤ ∫ t, |g t| := by
      simpa using
        (MeasureTheory.integral_mono_measure
          (μ := MeasureTheory.MeasureSpace.volume.restrict s)
          (ν := MeasureTheory.MeasureSpace.volume)
          (f := fun t : ℝ => |g t|)
          MeasureTheory.Measure.restrict_le_self h_nonneg_abs_g hg_integrable.norm)
    calc
      ∫ t in s, |g t| ≤ ∫ t, |g t| := h_le_total
      _ = 1 := h_abs_g_eq_one
  have h_sc_eq_tail : sᶜ = {t : ℝ | |t| ≥ δ} := by
    ext t
    constructor
    · intro ht
      have ht' : ¬ |t| < δ := by simpa [s] using ht
      exact le_of_not_gt ht'
    · intro ht
      have ht' : ¬ |t| < δ := not_lt_of_ge ht
      simpa [s] using ht'
  have h_far_mass_lt : ∫ t in sᶜ, |g t| < ε := by
    simpa [h_sc_eq_tail] using hg_tail
  have h_far_mass_le : ∫ t in sᶜ, |g t| ≤ ε := le_of_lt h_far_mass_lt
  have h_int_abs_le :
      ∫ t, |h t| ≤ ε * (∫ t in s, |g t|) + (2 * M) * (∫ t in sᶜ, |g t|) := by
    have h_sum_le :
        (∫ t in s, |h t| ∂MeasureTheory.MeasureSpace.volume) +
            (∫ t in sᶜ, |h t| ∂MeasureTheory.MeasureSpace.volume)
          ≤ (ε * (∫ t in s, |g t|)) + ((2 * M) * (∫ t in sᶜ, |g t|)) :=
      by exact add_le_add h_near_int_le h_far_int_le
    calc
      ∫ t, |h t| = (∫ t in s, |h t| ∂MeasureTheory.MeasureSpace.volume) +
          (∫ t in sᶜ, |h t| ∂MeasureTheory.MeasureSpace.volume) := by simpa using h_split_abs
      _ ≤ (ε * (∫ t in s, |g t|)) + ((2 * M) * (∫ t in sᶜ, |g t|)) := h_sum_le
  have h_mid_le :
      ε * (∫ t in s, |g t|) + (2 * M) * (∫ t in sᶜ, |g t|) ≤ ε * 1 + (2 * M) * ε := by
    have hsum := add_le_add
      (mul_le_mul_of_nonneg_left h_near_mass_le_one hε_nonneg)
      (mul_le_mul_of_nonneg_left h_far_mass_le h2M_nonneg)
    simpa using hsum
  have h_coeff_le : (1 + 2 * M) * ε ≤ (1 + 4 * M) * ε := by
    have h12_le_h14 : 1 + 2 * M ≤ 1 + 4 * M := by nlinarith [hM]
    exact mul_le_mul_of_nonneg_right h12_le_h14 hε_nonneg
  calc
    |realConvolutionFun f g x - f x| = |∫ t, h t| := by rw [h_rewrite_error]
    _ ≤ ∫ t, |h t| := by
          simpa [Real.norm_eq_abs] using
            (MeasureTheory.norm_integral_le_integral_norm (f := h))
    _ ≤ ε * (∫ t in s, |g t|) + (2 * M) * (∫ t in sᶜ, |g t|) := h_int_abs_le
    _ ≤ ε * 1 + (2 * M) * ε := h_mid_le
    _ = (1 + 2 * M) * ε := by ring
    _ ≤ (1 + 4 * M) * ε := h_coeff_le
#print axioms recovered_37
alias «convolution_approx_identity_bound» := recovered_37

lemma recovered_38
    (u v : ℝ → ℝ) :
    realConvolutionFun u v =
      MeasureTheory.convolution u v (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.MeasureSpace.volume := by
  funext x
  simpa [realConvolutionFun] using
    (MeasureTheory.convolution_mul_swap
      (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ))
      (f := u) (g := v) (x := x)).symm
#print axioms recovered_38
alias «helperForProposition_3_23_realConvolutionFun_eq_star» := recovered_38

lemma recovered_39
    (u : ℝ → ℝ) (hu : IsCompactlySupported u) :
    ∃ a b : ℝ, a ≤ b ∧ Function.support u ⊆ Set.Icc a b := by
  rcases hu with ⟨a, b, hab⟩
  refine ⟨a, b, hab.1, ?_⟩
  exact (Function.support_subset_iff').2 hab.2
#print axioms recovered_39
alias «helperForProposition_3_23_supportSubsetIcc_of_IsCompactlySupported» := recovered_39

lemma recovered_40
    (u : ℝ → ℝ) (hu : IsCompactlySupported u) :
    HasCompactSupport u := by
  rcases helperForProposition_3_23_supportSubsetIcc_of_IsCompactlySupported u hu with
    ⟨a, b, _, hsupp⟩
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc : IsCompact (Set.Icc a b)) hsupp
#print axioms recovered_40
alias «helperForProposition_3_23_hasCompactSupport_of_IsCompactlySupported» := recovered_40

lemma recovered_41
    (u v : ℝ → ℝ) (hu : IsCompactlySupported u) (hv : IsCompactlySupported v) :
    IsCompactlySupported (realConvolutionFun u v) := by
  rcases helperForProposition_3_23_supportSubsetIcc_of_IsCompactlySupported u hu with
    ⟨a, b, hab, hsupp_u⟩
  rcases helperForProposition_3_23_supportSubsetIcc_of_IsCompactlySupported v hv with
    ⟨c, d, hcd, hsupp_v⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hsupp_conv :
      Function.support (MeasureTheory.convolution u v L MeasureTheory.MeasureSpace.volume) ⊆
        Set.Icc (a + c) (b + d) := by
    intro x hx
    have hx_add : x ∈ Function.support u + Function.support v :=
      (MeasureTheory.support_convolution_subset (L := L)
        (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ))
        (f := u) (g := v)) hx
    rcases hx_add with ⟨y, hy, z, hz, rfl⟩
    exact ⟨add_le_add (hsupp_u hy).1 (hsupp_v hz).1, add_le_add (hsupp_u hy).2 (hsupp_v hz).2⟩
  have hzero_conv :
      ∀ x : ℝ, x ∉ Set.Icc (a + c) (b + d) →
        MeasureTheory.convolution u v L MeasureTheory.MeasureSpace.volume x = 0 :=
    (Function.support_subset_iff').1 hsupp_conv
  refine ⟨a + c, b + d, ?_⟩
  refine ⟨add_le_add hab hcd, ?_⟩
  intro x hx
  have hEqx :
      realConvolutionFun u v x = MeasureTheory.convolution u v L MeasureTheory.MeasureSpace.volume x := by
    have hEq := helperForProposition_3_23_realConvolutionFun_eq_star u v
    simpa [L] using congrArg (fun F : ℝ → ℝ => F x) hEq
  calc
    realConvolutionFun u v x = MeasureTheory.convolution u v L MeasureTheory.MeasureSpace.volume x := hEqx
    _ = 0 := hzero_conv x hx
#print axioms recovered_41
alias «helperForProposition_3_23_isCompactlySupported_convolutionFun» := recovered_41

lemma recovered_42
    (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hvs : IsCompactlySupported v) (hws : IsCompactlySupported w) :
    ∀ x : ℝ,
      realConvolutionFun u (fun t => v t + w t) x =
        realConvolutionFun u v x + realConvolutionFun u w x := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hvs' : HasCompactSupport v :=
    helperForProposition_3_23_hasCompactSupport_of_IsCompactlySupported v hvs
  have hws' : HasCompactSupport w :=
    helperForProposition_3_23_hasCompactSupport_of_IsCompactlySupported w hws
  have hconv_v : MeasureTheory.ConvolutionExists u v L MeasureTheory.MeasureSpace.volume :=
    hvs'.convolutionExists_right (L := L) hu.locallyIntegrable hv
  have hconv_w : MeasureTheory.ConvolutionExists u w L MeasureTheory.MeasureSpace.volume :=
    hws'.convolutionExists_right (L := L) hu.locallyIntegrable hw
  have hdistrib :
      MeasureTheory.convolution u (v + w) L MeasureTheory.MeasureSpace.volume =
        MeasureTheory.convolution u v L MeasureTheory.MeasureSpace.volume +
          MeasureTheory.convolution u w L MeasureTheory.MeasureSpace.volume :=
    MeasureTheory.ConvolutionExists.distrib_add (L := L) (μ := MeasureTheory.MeasureSpace.volume) hconv_v hconv_w
  intro x
  have hdistrib_x := congrArg (fun F : ℝ → ℝ => F x) hdistrib
  rw [helperForProposition_3_23_realConvolutionFun_eq_star u (fun t => v t + w t), helperForProposition_3_23_realConvolutionFun_eq_star u v, helperForProposition_3_23_realConvolutionFun_eq_star u w]
  simpa only [Pi.add_apply, L] using hdistrib_x
#print axioms recovered_42
alias «helperForProposition_3_23_convolution_add_right» := recovered_42

theorem recovered_43
    (f g h : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfs : IsCompactlySupported f) (hgs : IsCompactlySupported g)
    (hhs : IsCompactlySupported h) :
    (Continuous (realConvolutionFun f g) ∧ IsCompactlySupported (realConvolutionFun f g)) ∧
      (∀ x : ℝ, realConvolutionFun f g x = realConvolutionFun g f x) ∧
        (∀ x : ℝ,
          realConvolutionFun f (fun t => g t + h t) x =
            realConvolutionFun f g x + realConvolutionFun f h x) ∧
          (∀ c x : ℝ,
            realConvolutionFun f (fun t => c * g t) x =
              realConvolutionFun (fun t => c * f t) g x ∧
            realConvolutionFun f (fun t => c * g t) x =
              c * realConvolutionFun f g x) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hgs' : HasCompactSupport g :=
    helperForProposition_3_23_hasCompactSupport_of_IsCompactlySupported g hgs
  have hcont_conv :
      Continuous (MeasureTheory.convolution f g L MeasureTheory.MeasureSpace.volume) :=
    hgs'.continuous_convolution_right (L := L) hf.locallyIntegrable hg
  have hcont : Continuous (realConvolutionFun f g) := by
    rw [helperForProposition_3_23_realConvolutionFun_eq_star f g]
    simpa only [L] using hcont_conv
  have hcomp : IsCompactlySupported (realConvolutionFun f g) :=
    helperForProposition_3_23_isCompactlySupported_convolutionFun f g hfs hgs
  have hmul_flip : L.flip = L := by
    ext
    rfl
  have hflip :
      MeasureTheory.convolution g f L MeasureTheory.MeasureSpace.volume =
        MeasureTheory.convolution f g L MeasureTheory.MeasureSpace.volume := by
    simpa [hmul_flip, L] using
      (MeasureTheory.convolution_flip (L := L)
        (μ := (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ)) (f := f) (g := g))
  have hcomm : ∀ x : ℝ, realConvolutionFun f g x = realConvolutionFun g f x := by
    intro x
    have hflip_x := congrArg (fun F : ℝ → ℝ => F x) hflip
    rw [helperForProposition_3_23_realConvolutionFun_eq_star f g, helperForProposition_3_23_realConvolutionFun_eq_star g f]
    simpa only [L] using hflip_x.symm
  have hadd :
      ∀ x : ℝ,
        realConvolutionFun f (fun t => g t + h t) x =
          realConvolutionFun f g x + realConvolutionFun f h x :=
    helperForProposition_3_23_convolution_add_right f g h hf hg hh hgs hhs
  have hsmul_right :
      ∀ c x : ℝ,
        realConvolutionFun f (fun t => c * g t) x = c * realConvolutionFun f g x := by
    intro c x
    have hconv_smul :=
      MeasureTheory.convolution_smul (L := L) (μ := MeasureTheory.MeasureSpace.volume)
        (f := f) (g := g) (y := c)
    have hconv_smul_x := congrArg (fun F : ℝ → ℝ => F x) hconv_smul
    rw [helperForProposition_3_23_realConvolutionFun_eq_star f (fun t => c * g t), helperForProposition_3_23_realConvolutionFun_eq_star f g]
    simpa only [L, Pi.smul_apply, smul_eq_mul] using hconv_smul_x
  have hsmul_left :
      ∀ c x : ℝ,
        realConvolutionFun (fun t => c * f t) g x = c * realConvolutionFun f g x := by
    intro c x
    have hsmul_conv :=
      MeasureTheory.smul_convolution (L := L) (μ := MeasureTheory.MeasureSpace.volume)
        (f := f) (g := g) (y := c)
    have hsmul_conv_x := congrArg (fun F : ℝ → ℝ => F x) hsmul_conv
    rw [helperForProposition_3_23_realConvolutionFun_eq_star (fun t => c * f t) g, helperForProposition_3_23_realConvolutionFun_eq_star f g]
    simpa only [L, Pi.smul_apply, smul_eq_mul] using hsmul_conv_x
  refine ⟨⟨hcont, hcomp⟩, hcomm, hadd, ?_⟩
  intro c x
  constructor
  · calc
      realConvolutionFun f (fun t => c * g t) x = c * realConvolutionFun f g x := hsmul_right c x
      _ = realConvolutionFun (fun t => c * f t) g x := (hsmul_left c x).symm
  · exact hsmul_right c x
#print axioms recovered_43
alias «convolution_basic_properties» := recovered_43

def recovered_44 (f g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t)

                                                                                           

theorem recovered_owner_equation_44 (f g : ℝ → ℝ) : recovered_44 (f := f) (g := g) = (_root_.MeasureTheory.ConvolutionExists g f (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.volume) := by simp only [recovered_44, MeasureTheory.ConvolutionExists, MeasureTheory.ConvolutionExistsAt, ContinuousLinearMap.mul_apply', mul_comm]
#print axioms recovered_owner_equation_44
#print axioms recovered_44
abbrev ConvolutionDefined (f g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t)

                                                                                           

noncomputable def recovered_45 : ℝ → ℝ := fun x => if x = 0 then 1 else 0

                                                                                  

example : @recovered_45 = (by first | exact @_root_.diracDelta | (apply _root_.diracDelta <;> assumption) | (intros; apply _root_.diracDelta <;> assumption)) := rfl
#print axioms recovered_45
noncomputable abbrev diracDelta : ℝ → ℝ := fun x => if x = 0 then 1 else 0

                                                                                  

lemma recovered_46 :
    (fun t : ℝ => diracDelta t) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_diracDelta_ae_zero")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_diracDelta_ae_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_diracDelta_ae_zero") <;> assumption

#print axioms recovered_46
alias «diagnostic_diracDelta_ae_zero» := recovered_46

lemma recovered_47 (x : ℝ) :
    (fun t : ℝ => diracDelta (x - t)) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => 0 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_diracDelta_shift_ae_zero")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_diracDelta_shift_ae_zero") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_diracDelta_shift_ae_zero") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_diracDelta_shift_ae_zero") <;> assumption

#print axioms recovered_47
alias «diagnostic_diracDelta_shift_ae_zero» := recovered_47

lemma recovered_48 : MeasureTheory.Integrable diracDelta := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_integrable_diracDelta")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_integrable_diracDelta") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_integrable_diracDelta") <;> assumption

#print axioms recovered_48
alias «diagnostic_integrable_diracDelta» := recovered_48

lemma recovered_49 (x : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => diracDelta (x - t)) := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_integrable_diracDelta_shift")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_integrable_diracDelta_shift") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_integrable_diracDelta_shift") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.diagnostic_integrable_diracDelta_shift") <;> assumption

#print axioms recovered_49
alias «diagnostic_integrable_diracDelta_shift» := recovered_49

lemma recovered_50 (x : ℝ) :
    realConvolutionFun (fun _ : ℝ => (1 : ℝ)) diracDelta x = 0 := by
  rw [realConvolutionFun]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [diagnostic_diracDelta_ae_zero] with t ht
  simp [ht]
#print axioms recovered_50
alias «diagnostic_realConvolutionFun_constOne_diracDelta_eq_zero» := recovered_50

lemma recovered_51 (x : ℝ) :
    realConvolutionFun diracDelta (fun _ : ℝ => (1 : ℝ)) x = 0 := by
  rw [realConvolutionFun]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  filter_upwards [diagnostic_diracDelta_shift_ae_zero x] with t ht
  simp [ht]
#print axioms recovered_51
alias «diagnostic_realConvolutionFun_diracDelta_constOne_eq_zero» := recovered_51

lemma recovered_52 :
    ¬ (∀ x : ℝ,
        realConvolutionFun (fun _ : ℝ => (1 : ℝ)) diracDelta x = (1 : ℝ) ∧
        realConvolutionFun diracDelta (fun _ : ℝ => (1 : ℝ)) x = (1 : ℝ)) := by
  intro hIdentity
  have hAtZero := hIdentity 0
  have hLeft : realConvolutionFun (fun _ : ℝ => (1 : ℝ)) diracDelta 0 = 0 :=
    diagnostic_realConvolutionFun_constOne_diracDelta_eq_zero 0
  have h01 : (0 : ℝ) = 1 := by
    simpa [hLeft] using hAtZero.1
  norm_num at h01
#print axioms recovered_52
alias «diagnostic_diracDelta_identity_counterexample» := recovered_52

lemma recovered_53 :
    ConvolutionDefined (fun _ : ℝ => (1 : ℝ)) diracDelta := by
  intro x
  simpa using diagnostic_integrable_diracDelta
#print axioms recovered_53
alias «diagnostic_convolutionDefined_constOne_diracDelta» := recovered_53

lemma recovered_54 :
    ConvolutionDefined diracDelta (fun _ : ℝ => (1 : ℝ)) := by
  intro x
  simpa using diagnostic_integrable_diracDelta_shift x
#print axioms recovered_54
alias «diagnostic_convolutionDefined_diracDelta_constOne» := recovered_54

lemma recovered_55 :
    ∃ f g h : ℝ → ℝ,
      ConvolutionDefined f g ∧
      ConvolutionDefined g h ∧
      ConvolutionDefined (realConvolutionFun f g) h ∧
      ConvolutionDefined f (realConvolutionFun g h) ∧
      ConvolutionDefined f diracDelta ∧
      ConvolutionDefined diracDelta f ∧
      ¬ (∀ x : ℝ,
          realConvolutionFun f diracDelta x = f x ∧
          realConvolutionFun diracDelta f x = f x) := by
  refine ⟨(fun _ : ℝ => (1 : ℝ)), (fun _ : ℝ => (0 : ℝ)), (fun _ : ℝ => (0 : ℝ)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, diagnostic_convolutionDefined_constOne_diracDelta,
    diagnostic_convolutionDefined_diracDelta_constOne, ?_⟩
  · intro x
    simp [MeasureTheory.integrable_zero]
  · intro x
    simp [MeasureTheory.integrable_zero]
  · intro x
    simp [realConvolutionFun, MeasureTheory.integrable_zero]
  · intro x
    simp [realConvolutionFun, MeasureTheory.integrable_zero]
  · simpa using diagnostic_diracDelta_identity_counterexample
#print axioms recovered_55
alias «diagnostic_counterexample_data_for_convolution_associativity_derivative_identity» := recovered_55

theorem recovered_56
    (f g h : ℝ → ℝ)
    (hfg : ConvolutionDefined f g)
    (hgh : ConvolutionDefined g h)
    (hfg_h : ConvolutionDefined (realConvolutionFun f g) h)
    (hf_gh : ConvolutionDefined f (realConvolutionFun g h))
    (hfd : ConvolutionDefined f diracDelta)
    (hdf : ConvolutionDefined diracDelta f)
    (hassoc : ∀ x : ℝ,
      realConvolutionFun (realConvolutionFun f g) h x =
        realConvolutionFun f (realConvolutionFun g h) x)
    (hderiv :
      (Differentiable ℝ f ∧ Differentiable ℝ g ∧
          ConvolutionDefined (deriv f) g ∧ ConvolutionDefined f (deriv g)) →
        (Differentiable ℝ (realConvolutionFun f g) ∧
          (∀ x : ℝ,
            deriv (realConvolutionFun f g) x =
              realConvolutionFun (deriv f) g x) ∧
          (∀ x : ℝ,
            deriv (realConvolutionFun f g) x =
              realConvolutionFun f (deriv g) x))) :
    (∀ x : ℝ,
      realConvolutionFun (realConvolutionFun f g) h x =
        realConvolutionFun f (realConvolutionFun g h) x) ∧
      ((Differentiable ℝ f ∧ Differentiable ℝ g ∧
          ConvolutionDefined (deriv f) g ∧ ConvolutionDefined f (deriv g)) →
        (Differentiable ℝ (realConvolutionFun f g) ∧
          (∀ x : ℝ,
            deriv (realConvolutionFun f g) x =
              realConvolutionFun (deriv f) g x) ∧
          (∀ x : ℝ,
            deriv (realConvolutionFun f g) x =
              realConvolutionFun f (deriv g) x))) ∧
      (∀ x : ℝ,
        realConvolutionFun f diracDelta x = 0 ∧
        realConvolutionFun diracDelta f x = 0) := by
  have _ := hfg
  have _ := hgh
  have _ := hfg_h
  have _ := hf_gh
  have _ := hfd
  have _ := hdf
  refine ⟨hassoc, hderiv, ?_⟩
  intro x
  constructor
  · rw [realConvolutionFun]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [diagnostic_diracDelta_ae_zero] with t ht
    simp [ht]
  · rw [realConvolutionFun]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [diagnostic_diracDelta_shift_ae_zero x] with t ht
    simp [ht]
#print axioms recovered_56
alias «convolution_associativity_derivative_identity» := recovered_56

lemma recovered_57 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.zero_mem_Icc01")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.zero_mem_Icc01") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.zero_mem_Icc01") <;> assumption

#print axioms recovered_57
alias «zero_mem_Icc01» := recovered_57

lemma recovered_58 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.one_mem_Icc01")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.one_mem_Icc01") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.one_mem_Icc01") <;> assumption

#print axioms recovered_58
alias «one_mem_Icc01» := recovered_58

lemma recovered_59 {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : x < 0 ∨ 1 < x := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForLemma_3_5_notMem_Icc01_split")
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForLemma_3_5_notMem_Icc01_split") (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForLemma_3_5_notMem_Icc01_split") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section08.0.helperForLemma_3_5_notMem_Icc01_split") <;> assumption

#print axioms recovered_59
alias «helperForLemma_3_5_notMem_Icc01_split» := recovered_59

lemma recovered_60
    (h01 : (0 : ℝ) ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0)
    {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    Set.IccExtend h01 f x = 0 := by
  first
  | exact _root_.Set.IccExtend_eq_zero_of_not_mem
  | exact _root_.Set.IccExtend_eq_zero_of_not_mem (h01 := h01) (f := f) (hf0 := hf0) (hf1 := hf1) (x := x) (hx := hx)
  | solve | apply _root_.Set.IccExtend_eq_zero_of_not_mem <;> assumption
  | solve | symm; apply _root_.Set.IccExtend_eq_zero_of_not_mem <;> assumption

#print axioms recovered_60
alias «helperForLemma_3_5_IccExtend_zero_outside» := recovered_60

lemma recovered_61
    (h01 : (0 : ℝ) ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0) :
    Set.IccExtend h01 f =
      (fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0) := by
  first
  | exact _root_.Set.IccExtend_eq_zeroExtension
  | exact _root_.Set.IccExtend_eq_zeroExtension (h01 := h01) (f := f) (hf0 := hf0) (hf1 := hf1)
  | solve | apply _root_.Set.IccExtend_eq_zeroExtension <;> assumption
  | solve | symm; apply _root_.Set.IccExtend_eq_zeroExtension <;> assumption

#print axioms recovered_61
alias «helperForLemma_3_5_IccExtend_eq_ifExtension» := recovered_61

lemma recovered_62
    (h01 : (0 : ℝ) ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (hf : Continuous f) :
    Continuous (Set.IccExtend h01 f) := by
  first
  | exact _root_.Continuous.Icc_extend'
  | exact _root_.Continuous.Icc_extend' (h01 := h01) (f := f) (hf := hf)
  | solve | apply _root_.Continuous.Icc_extend' <;> assumption
  | solve | symm; apply _root_.Continuous.Icc_extend' <;> assumption

#print axioms recovered_62
alias «helperForLemma_3_5_continuous_IccExtend» := recovered_62

lemma recovered_63
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0) :
    let F : ℝ → ℝ :=
      fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0
    Continuous F := by
  let h01 : (0 : ℝ) ≤ 1 := by norm_num
  change Continuous (fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0)
  have hcont : Continuous (Set.IccExtend h01 f) :=
    helperForLemma_3_5_continuous_IccExtend h01 f hf
  have hEq : Set.IccExtend h01 f =
      (fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0) :=
    helperForLemma_3_5_IccExtend_eq_ifExtension h01 f hf0 hf1
  rw [← hEq]
  exact hcont
#print axioms recovered_63
alias «continuous_extension_by_zero_Icc01» := recovered_63

theorem recovered_64
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x| ≤ ε := by
  first
  | exact _root_.weierstrassApproximationOnIcc01_zeroEndpoints
  | exact _root_.weierstrassApproximationOnIcc01_zeroEndpoints (f := f) (hf := hf) (hf0 := hf0) (hf1 := hf1)
  | solve | apply _root_.weierstrassApproximationOnIcc01_zeroEndpoints <;> assumption
  | solve | symm; apply _root_.weierstrassApproximationOnIcc01_zeroEndpoints <;> assumption

#print axioms recovered_64
alias «weierstrassApproximationOnIcc01_zeroEndpoints» := recovered_64

theorem recovered_65
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x| ≤ ε := by
  intro ε hε
  have h01 : (0 : ℝ) < 1 := by
    norm_num
  exact weierstrassApproximationOnIcc (a := 0) (b := 1) h01 f hf ε hε
#print axioms recovered_65
alias «weierstrassApproximationOnIcc01» := recovered_65

theorem recovered_66
    (a b : ℝ) (hab : a < b) (f : Set.Icc a b → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ y : Set.Icc a b, |p.eval y.1 - f y| ≤ ε := by
  first
  | exact _root_.weierstrassApproximationOnIcc
  | exact _root_.weierstrassApproximationOnIcc (a := a) (b := b) (hab := hab) (f := f) (hf := hf)
  | solve | apply _root_.weierstrassApproximationOnIcc <;> assumption
  | solve | symm; apply _root_.weierstrassApproximationOnIcc <;> assumption

#print axioms recovered_66
alias «weierstrassApproximationOnIcc_sup» := recovered_66
end Section08
end Chap03



end Recovery_F_197fbd59c54b2657b99ee997
