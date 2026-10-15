import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section08
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_197fbd59c54b2657b99ee997



section Chap03
section Section08

open scoped Pointwise
open Filter

/-  Definition 3.12: Let `a,b ∈ ℝ` with `a ≤ b`. A polynomial on `[a,b]` is a function
`f : [a,b] → ℝ` for which there exist `n ≥ 0` and coefficients `c₀, …, cₙ ∈ ℝ` such that
`f(x) = ∑_{i=0}^n cᵢ x^i` for all `x ∈ [a,b]`. If `f` is a polynomial and `n` is the
largest index with `cₙ ≠ 0`, then `n` is called the degree of `f`. -/

def recovered_0 (a b : ℝ) (f : Set.Icc a b → ℝ) : Prop :=
  a ≤ b ∧ ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, f x = p.eval x.1

/-  A natural number `n` is the degree of `f` on `[a,b]` if `f` agrees on `[a,b]`
with a nonzero real polynomial of natDegree `n`. -/

example : @recovered_0 = @_root_.IsPolynomialOn := rfl
#print axioms recovered_0

def recovered_1 (a b : ℝ) (f : Set.Icc a b → ℝ) (n : ℕ) : Prop :=
  a ≤ b ∧
    ∃ p : Polynomial ℝ,
      (∀ x : Set.Icc a b, f x = p.eval x.1) ∧ p.natDegree = n ∧ p.coeff n ≠ 0

/-  The specific function `x ↦ 3x^4 + 2x^3 - 4x + 5` on `[1,2]`. -/

example : @recovered_1 = @_root_.IsPolynomialDegreeOn := rfl
#print axioms recovered_1

def recovered_2 : Set.Icc (1 : ℝ) 2 → ℝ :=
  fun x => 3 * x.1 ^ 4 + 2 * x.1 ^ 3 - 4 * x.1 + 5

/-  Helper for Example 3.8.2: evaluation of the witness polynomial equals the given function. -/

example : @recovered_2 = @_root_.examplePolynomialFunctionOnIcc := rfl
#print axioms recovered_2

lemma recovered_3 (x : Set.Icc (1 : ℝ) 2) :
    examplePolynomialFunctionOnIcc x =
      (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).eval x.1 := by
  first
  | exact _root_.helperForExample_3_8_2_eval_witness
  | solve | apply _root_.helperForExample_3_8_2_eval_witness <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).natDegree = 4 := by
  first
  | exact _root_.helperForExample_3_8_2_natDegree_witness
  | solve | apply _root_.helperForExample_3_8_2_natDegree_witness <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    (3 * (Polynomial.X : Polynomial ℝ) ^ 4 + 2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 5).coeff 4 ≠ 0 := by
  first
  | exact _root_.helperForExample_3_8_2_coeff4_witness_ne_zero
  | solve | apply _root_.helperForExample_3_8_2_coeff4_witness_ne_zero <;> assumption

#print axioms recovered_5

theorem recovered_6 :
    IsPolynomialDegreeOn (1 : ℝ) 2 examplePolynomialFunctionOnIcc 4 := by
  first
  | exact _root_.example_3_8_2
  | solve | apply _root_.example_3_8_2 <;> assumption

#print axioms recovered_6

def recovered_7 (a b : ℝ) :
    Set (BoundedContinuousFunction (Set.Icc a b) ℝ) :=
  {f | IsPolynomialOn a b f}

/-  Helper for Text 3.8.1: a polynomial bundled as a bounded continuous function belongs to
`polynomialFunctionsOnIcc`. -/

example : @recovered_7 = @_root_.polynomialFunctionsOnIcc := rfl
#print axioms recovered_7

lemma recovered_8
    (a b : ℝ) (h : a ≤ b) (p : Polynomial ℝ) :
    BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b)) ∈
      polynomialFunctionsOnIcc a b := by
  first
  | exact _root_.helperForText_3_8_1_polynomial_bcf_mem
  | solve | apply _root_.helperForText_3_8_1_polynomial_bcf_mem <;> assumption

#print axioms recovered_8

lemma recovered_9
    (a b ε : ℝ) (f : BoundedContinuousFunction (Set.Icc a b) ℝ) (p : Polynomial ℝ)
    (hnorm : ‖p.toContinuousMapOn (Set.Icc a b) - f.toContinuousMap‖ < ε) :
    dist (BoundedContinuousFunction.mkOfCompact (p.toContinuousMapOn (Set.Icc a b))) f < ε := by
  first
  | exact _root_.helperForText_3_8_1_dist_mkOfCompact_lt
  | solve | apply _root_.helperForText_3_8_1_dist_mkOfCompact_lt <;> assumption

#print axioms recovered_9

lemma recovered_10
    (a b : ℝ) (h : a ≤ b) (f : BoundedContinuousFunction (Set.Icc a b) ℝ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ polynomialFunctionsOnIcc a b, dist g f < ε := by
  first
  | exact _root_.helperForText_3_8_1_exists_polynomial_in_ball
  | solve | apply _root_.helperForText_3_8_1_exists_polynomial_in_ball <;> assumption

#print axioms recovered_10

theorem recovered_11
    (a b : ℝ) (h : a ≤ b) :
    Dense (polynomialFunctionsOnIcc a b) := by
  first
  | exact _root_.polynomialFunctionsOnIcc_dense
  | solve | apply _root_.polynomialFunctionsOnIcc_dense <;> assumption

#print axioms recovered_11

lemma recovered_12
    (p : Polynomial ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp x / 2 ≤ |Real.exp x - p.eval x| := by
  first
  | exact _root_.helperForText_3_8_2_eventually_halfExp_le_absDiff
  | solve | apply _root_.helperForText_3_8_2_eventually_halfExp_le_absDiff <;> assumption

#print axioms recovered_12

lemma recovered_13
    (p : Polynomial ℝ) (M : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, M < |Real.exp x - p.eval x| := by
  first
  | exact _root_.helperForText_3_8_2_eventually_gt_anyBound_absDiff
  | solve | apply _root_.helperForText_3_8_2_eventually_gt_anyBound_absDiff <;> assumption

#print axioms recovered_13

lemma recovered_14
    (p : Polynomial ℝ) :
    (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤ := by
  first
  | exact _root_.helperForText_3_8_2_iSup_eq_top_absDiff
  | solve | apply _root_.helperForText_3_8_2_iSup_eq_top_absDiff <;> assumption

#print axioms recovered_14

lemma recovered_15
    (p : ℕ → Polynomial ℝ)
    (hConv : TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop) :
    ∃ N : ℕ, ∀ x : ℝ, |Real.exp x - (p N).eval x| < 1 := by
  first
  | exact _root_.helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound
  | solve | apply _root_.helperForText_3_8_2_uniformly_convergent_sequence_has_global_bound <;> assumption

#print axioms recovered_15

theorem recovered_16 :
    (∀ p : Polynomial ℝ,
      (⨆ x : ℝ, ((|Real.exp x - p.eval x| : ℝ) : WithTop ℝ)) = ⊤) ∧
    ¬ ∃ p : ℕ → Polynomial ℝ,
        TendstoUniformly (fun n x => (p n).eval x) Real.exp atTop := by
  first
  | exact _root_.failure_uniform_polynomial_approximation_real_exp
  | solve | apply _root_.failure_uniform_polynomial_approximation_real_exp <;> assumption

#print axioms recovered_16

lemma recovered_17
    (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ,
      ‖p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ))‖ < ε := by
  first
  | exact _root_.helperForTheorem_3_11_polynomial_near_bundled_map
  | solve | apply _root_.helperForTheorem_3_11_polynomial_near_bundled_map <;> assumption

#print axioms recovered_17

lemma recovered_18
    (a b ε : ℝ) (F G : C(Set.Icc a b, ℝ))
    (hFG : ‖F - G‖ < ε) :
    ∀ x : Set.Icc a b, |F x - G x| < ε := by
  first
  | exact _root_.helperForTheorem_3_11_pointwise_lt_of_supnorm_lt
  | solve | apply _root_.helperForTheorem_3_11_pointwise_lt_of_supnorm_lt <;> assumption

#print axioms recovered_18

lemma recovered_19
    (a b ε : ℝ) (f : Set.Icc a b → ℝ) (hf : Continuous f)
    (p : Polynomial ℝ)
    (hpoint :
      ∀ x : Set.Icc a b,
        |(p.toContinuousMapOn (Set.Icc a b) - (⟨f, hf⟩ : C(Set.Icc a b, ℝ)) ) x| < ε) :
    ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε := by
  first
  | exact _root_.helperForTheorem_3_11_eval_form_and_weakening
  | solve | apply _root_.helperForTheorem_3_11_eval_form_and_weakening <;> assumption

#print axioms recovered_19

theorem recovered_20
    (a b : ℝ) (h : a < b) (f : Set.Icc a b → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc a b, |p.eval x.1 - f x| ≤ ε := by
  first
  | exact _root_.weierstrassApproximationOnIcc
  | solve | apply _root_.weierstrassApproximationOnIcc <;> assumption

#print axioms recovered_20

def recovered_21 (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  a ≤ b ∧ ∀ x : ℝ, x ∉ Set.Icc a b → f x = 0

/-  Helper for Theorem 3.12: the restriction of a continuous real function to `[0,1]`
is continuous. -/

example : @recovered_21 = @_root_.IsSupportedOnIcc := rfl
#print axioms recovered_21

lemma recovered_22
    (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x : Set.Icc (0 : ℝ) 1 => f x.1) := by
  first
  | exact _root_.helperForTheorem_3_12_restrict_continuousOnIcc01
  | solve | apply _root_.helperForTheorem_3_12_restrict_continuousOnIcc01 <;> assumption

#print axioms recovered_22

lemma recovered_23
    (f : ℝ → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ,
      ∀ x : Set.Icc (0 : ℝ) 1,
        |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| ≤ ε := by
  first
  | exact _root_.helperForTheorem_3_12_exists_polynomial_onIcc01
  | solve | apply _root_.helperForTheorem_3_12_exists_polynomial_onIcc01 <;> assumption

#print axioms recovered_23

lemma recovered_24
    (f : ℝ → ℝ) (p : Polynomial ℝ) (x : Set.Icc (0 : ℝ) 1) :
    |p.eval x.1 - (fun y : Set.Icc (0 : ℝ) 1 => f y.1) x| = |p.eval x.1 - f x.1| := by
  first
  | exact _root_.helperForTheorem_3_12_rewrite_restricted_value
  | solve | apply _root_.helperForTheorem_3_12_rewrite_restricted_value <;> assumption

#print axioms recovered_24

theorem recovered_25
    (f : ℝ → ℝ) (hf : Continuous f) (hfs : IsSupportedOnIcc 0 1 f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x.1| ≤ ε := by
  first
  | exact _root_.weierstrassApproximation_supportedOnIcc01
  | solve | apply _root_.weierstrassApproximation_supportedOnIcc01 <;> assumption

#print axioms recovered_25

def recovered_26 (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, IsSupportedOnIcc a b f

/-  The integral over `ℝ` of a function supported on `[a,b]`, defined as the interval
integral over `[a,b]`. -/

example : @recovered_26 = @_root_.IsCompactlySupported := rfl
#print axioms recovered_26

noncomputable def recovered_27 (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, f x

/-  Helper for Lemma 3.1: a continuous function supported on `[a,b]` vanishes at `a`. -/

example : @recovered_27 = @_root_.compactSupportIntegral := rfl
#print axioms recovered_27

lemma recovered_28
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    f a = 0 := by
  first
  | exact _root_.helperForLemma_3_1_leftEndpoint_zero_of_supported
  | solve | apply _root_.helperForLemma_3_1_leftEndpoint_zero_of_supported <;> assumption

#print axioms recovered_28

lemma recovered_29
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    f b = 0 := by
  first
  | exact _root_.helperForLemma_3_1_rightEndpoint_zero_of_supported
  | solve | apply _root_.helperForLemma_3_1_rightEndpoint_zero_of_supported <;> assumption

#print axioms recovered_29

lemma recovered_30
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : IsSupportedOnIcc a b f) :
    Function.support f ⊆ Set.Ioc a b := by
  first
  | exact _root_.helperForLemma_3_1_support_subset_Ioc_of_supported
  | solve | apply _root_.helperForLemma_3_1_support_subset_Ioc_of_supported <;> assumption

#print axioms recovered_30

lemma recovered_31
    (f : ℝ → ℝ) (hf : Continuous f) (a b c d : ℝ)
    (hab : IsSupportedOnIcc a b f) (hcd : IsSupportedOnIcc c d f) :
    ∫ x in a..b, f x = ∫ x in c..d, f x := by
  first
  | exact _root_.integral_eq_of_supported_on_two_Icc
  | solve | apply _root_.integral_eq_of_supported_on_two_Icc <;> assumption

#print axioms recovered_31

def recovered_32 (ε δ : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < ε ∧ 0 < δ ∧ δ < 1 ∧
    IsSupportedOnIcc (-1) 1 f ∧
    (∀ x : ℝ, 0 ≤ f x) ∧
    Continuous f ∧
    (∫ x, f x) = 1 ∧
    ∀ x : ℝ, δ ≤ |x| → |x| ≤ 1 → |f x| ≤ ε

/-  Lemma 3.2: [Polynomials can approximate the identity] For every `ε > 0` and
every `δ` with `0 < δ < 1`, there exists a real polynomial `P` such that
`|P(x) - x| ≤ ε` for all `x ∈ [-1,-δ] ∪ [δ,1]`; in particular, such `P` gives an
`(ε,δ)`-approximation to the identity on `[-1,1]`. -/

example : @recovered_32 = @_root_.IsApproximationToIdentity := rfl
#print axioms recovered_32

lemma recovered_33
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ p : Polynomial ℝ, ∀ x : ℝ,
      x ∈ Set.Icc (-1 : ℝ) (-δ) ∪ Set.Icc δ 1 → |p.eval x - x| ≤ ε := by
  first
  | exact _root_.exists_polynomial_approximate_identity
  | solve | apply _root_.exists_polynomial_approximate_identity <;> assumption

#print axioms recovered_33

noncomputable def recovered_34
    (f g : {f : ℝ → ℝ // Continuous f ∧ IsCompactlySupported f}) : ℝ → ℝ :=
  fun x => ∫ y, f.1 y * g.1 (x - y)

/-  Convolution of two real functions, defined by `(f*g)(x) = ∫ t, f (x - t) * g t`. -/

example : @recovered_34 = @_root_.realConvolution := rfl
#print axioms recovered_34

noncomputable def recovered_35 (f g : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ t, f (x - t) * g t

/-  Lemma 3.3: Let `f : ℝ → ℝ` be continuous with support in `[0,1]` and let
`g : ℝ → ℝ` be continuous with support in `[-1,1]`. If there exist `n ≥ 0` and real
coefficients so that `g` agrees with a polynomial of degree at most `n` on `[-1,1]`,
then the convolution `f*g` is a polynomial of degree at most `n` on `[0,1]`
(in particular, it is a polynomial on `[0,1]`). -/

example : @recovered_35 = @_root_.realConvolutionFun := rfl
#print axioms recovered_35

lemma recovered_36
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfs : IsSupportedOnIcc 0 1 f) (hgs : IsSupportedOnIcc (-1) 1 g)
    (hgp : ∃ n : ℕ, ∃ p : Polynomial ℝ,
      p.natDegree ≤ n ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, g x = p.eval x) :
    ∃ n : ℕ, ∃ q : Polynomial ℝ,
      q.natDegree ≤ n ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, realConvolutionFun f g x = q.eval x := by
  first
  | exact _root_.convolution_polynomial_on_Icc
  | solve | apply _root_.convolution_polynomial_on_Icc <;> assumption

#print axioms recovered_36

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
  first
  | exact _root_.convolution_approx_identity_bound
  | solve | apply _root_.convolution_approx_identity_bound <;> assumption

#print axioms recovered_37

lemma recovered_38
    (u v : ℝ → ℝ) :
    realConvolutionFun u v =
      MeasureTheory.convolution u v (ContinuousLinearMap.mul ℝ ℝ) MeasureTheory.MeasureSpace.volume := by
  first
  | exact _root_.helperForProposition_3_23_realConvolutionFun_eq_star
  | solve | apply _root_.helperForProposition_3_23_realConvolutionFun_eq_star <;> assumption

#print axioms recovered_38

lemma recovered_39
    (u : ℝ → ℝ) (hu : IsCompactlySupported u) :
    ∃ a b : ℝ, a ≤ b ∧ Function.support u ⊆ Set.Icc a b := by
  first
  | exact _root_.helperForProposition_3_23_supportSubsetIcc_of_IsCompactlySupported
  | solve | apply _root_.helperForProposition_3_23_supportSubsetIcc_of_IsCompactlySupported <;> assumption

#print axioms recovered_39

lemma recovered_40
    (u : ℝ → ℝ) (hu : IsCompactlySupported u) :
    HasCompactSupport u := by
  first
  | exact _root_.helperForProposition_3_23_hasCompactSupport_of_IsCompactlySupported
  | solve | apply _root_.helperForProposition_3_23_hasCompactSupport_of_IsCompactlySupported <;> assumption

#print axioms recovered_40

lemma recovered_41
    (u v : ℝ → ℝ) (hu : IsCompactlySupported u) (hv : IsCompactlySupported v) :
    IsCompactlySupported (realConvolutionFun u v) := by
  first
  | exact _root_.helperForProposition_3_23_isCompactlySupported_convolutionFun
  | solve | apply _root_.helperForProposition_3_23_isCompactlySupported_convolutionFun <;> assumption

#print axioms recovered_41

lemma recovered_42
    (u v w : ℝ → ℝ) (hu : Continuous u) (hv : Continuous v) (hw : Continuous w)
    (hvs : IsCompactlySupported v) (hws : IsCompactlySupported w) :
    ∀ x : ℝ,
      realConvolutionFun u (fun t => v t + w t) x =
        realConvolutionFun u v x + realConvolutionFun u w x := by
  first
  | exact _root_.helperForProposition_3_23_convolution_add_right
  | solve | apply _root_.helperForProposition_3_23_convolution_add_right <;> assumption

#print axioms recovered_42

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
  first
  | exact _root_.convolution_basic_properties
  | solve | apply _root_.convolution_basic_properties <;> assumption

#print axioms recovered_43

def recovered_44 (f g : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, MeasureTheory.Integrable (fun t : ℝ => f (x - t) * g t)

/-  A formal Dirac delta distribution, treated as a function for convolution statements. -/

example : @recovered_44 = @_root_.ConvolutionDefined := rfl
#print axioms recovered_44

noncomputable def recovered_45 : ℝ → ℝ := fun x => if x = 0 then 1 else 0

/-  `diracDelta` is equal almost everywhere to `0` for Lebesgue measure on `ℝ`. -/

example : @recovered_45 = @_root_.diracDelta := rfl
#print axioms recovered_45

lemma recovered_46 :
    (fun t : ℝ => diracDelta t) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => 0 := by
  first
  | exact _root_.diagnostic_diracDelta_ae_zero
  | solve | apply _root_.diagnostic_diracDelta_ae_zero <;> assumption

#print axioms recovered_46

lemma recovered_47 (x : ℝ) :
    (fun t : ℝ => diracDelta (x - t)) =ᵐ[MeasureTheory.MeasureSpace.volume] fun _ => 0 := by
  first
  | exact _root_.diagnostic_diracDelta_shift_ae_zero
  | solve | apply _root_.diagnostic_diracDelta_shift_ae_zero <;> assumption

#print axioms recovered_47

lemma recovered_48 : MeasureTheory.Integrable diracDelta := by
  first
  | exact _root_.diagnostic_integrable_diracDelta
  | solve | apply _root_.diagnostic_integrable_diracDelta <;> assumption

#print axioms recovered_48

lemma recovered_49 (x : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ => diracDelta (x - t)) := by
  first
  | exact _root_.diagnostic_integrable_diracDelta_shift
  | solve | apply _root_.diagnostic_integrable_diracDelta_shift <;> assumption

#print axioms recovered_49

lemma recovered_50 (x : ℝ) :
    realConvolutionFun (fun _ : ℝ => (1 : ℝ)) diracDelta x = 0 := by
  first
  | exact _root_.diagnostic_realConvolutionFun_constOne_diracDelta_eq_zero
  | solve | apply _root_.diagnostic_realConvolutionFun_constOne_diracDelta_eq_zero <;> assumption

#print axioms recovered_50

lemma recovered_51 (x : ℝ) :
    realConvolutionFun diracDelta (fun _ : ℝ => (1 : ℝ)) x = 0 := by
  first
  | exact _root_.diagnostic_realConvolutionFun_diracDelta_constOne_eq_zero
  | solve | apply _root_.diagnostic_realConvolutionFun_diracDelta_constOne_eq_zero <;> assumption

#print axioms recovered_51

lemma recovered_52 :
    ¬ (∀ x : ℝ,
        realConvolutionFun (fun _ : ℝ => (1 : ℝ)) diracDelta x = (1 : ℝ) ∧
        realConvolutionFun diracDelta (fun _ : ℝ => (1 : ℝ)) x = (1 : ℝ)) := by
  first
  | exact _root_.diagnostic_diracDelta_identity_counterexample
  | solve | apply _root_.diagnostic_diracDelta_identity_counterexample <;> assumption

#print axioms recovered_52

lemma recovered_53 :
    ConvolutionDefined (fun _ : ℝ => (1 : ℝ)) diracDelta := by
  first
  | exact _root_.diagnostic_convolutionDefined_constOne_diracDelta
  | solve | apply _root_.diagnostic_convolutionDefined_constOne_diracDelta <;> assumption

#print axioms recovered_53

lemma recovered_54 :
    ConvolutionDefined diracDelta (fun _ : ℝ => (1 : ℝ)) := by
  first
  | exact _root_.diagnostic_convolutionDefined_diracDelta_constOne
  | solve | apply _root_.diagnostic_convolutionDefined_diracDelta_constOne <;> assumption

#print axioms recovered_54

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
  first
  | exact _root_.diagnostic_convolution_counterexample
  | solve | apply _root_.diagnostic_convolution_counterexample <;> assumption

#print axioms recovered_55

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
  first
  | exact _root_.convolution_associativity_derivative_identity
  | solve | apply _root_.convolution_associativity_derivative_identity <;> assumption

#print axioms recovered_56

lemma recovered_57 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.zero_mem_Icc01
  | solve | apply _root_.zero_mem_Icc01 <;> assumption

#print axioms recovered_57

lemma recovered_58 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.one_mem_Icc01
  | solve | apply _root_.one_mem_Icc01 <;> assumption

#print axioms recovered_58

lemma recovered_59 {x : ℝ}
    (hx : x ∉ Set.Icc (0 : ℝ) 1) : x < 0 ∨ 1 < x := by
  first
  | exact _root_.helperForLemma_3_5_notMem_Icc01_split
  | solve | apply _root_.helperForLemma_3_5_notMem_Icc01_split <;> assumption

#print axioms recovered_59

lemma recovered_60
    (h01 : (0 : ℝ) ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0)
    {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    Set.IccExtend h01 f x = 0 := by
  first
  | exact _root_.helperForLemma_3_5_IccExtend_zero_outside
  | solve | apply _root_.helperForLemma_3_5_IccExtend_zero_outside <;> assumption

#print axioms recovered_60

lemma recovered_61
    (h01 : (0 : ℝ) ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0) :
    Set.IccExtend h01 f =
      (fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0) := by
  first
  | exact _root_.helperForLemma_3_5_IccExtend_eq_ifExtension
  | solve | apply _root_.helperForLemma_3_5_IccExtend_eq_ifExtension <;> assumption

#print axioms recovered_61

lemma recovered_62
    (h01 : (0 : ℝ) ≤ 1)
    (f : Set.Icc (0 : ℝ) 1 → ℝ)
    (hf : Continuous f) :
    Continuous (Set.IccExtend h01 f) := by
  first
  | exact _root_.helperForLemma_3_5_continuous_IccExtend
  | solve | apply _root_.helperForLemma_3_5_continuous_IccExtend <;> assumption

#print axioms recovered_62

lemma recovered_63
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0) :
    let F : ℝ → ℝ :=
      fun x => if h : x ∈ Set.Icc (0 : ℝ) 1 then f ⟨x, h⟩ else 0
    Continuous F := by
  first
  | exact _root_.continuous_extension_by_zero_Icc01
  | solve | apply _root_.continuous_extension_by_zero_Icc01 <;> assumption

#print axioms recovered_63

theorem recovered_64
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f)
    (hf0 : f ⟨0, zero_mem_Icc01⟩ = 0)
    (hf1 : f ⟨1, one_mem_Icc01⟩ = 0) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x| ≤ ε := by
  first
  | exact _root_.weierstrassApproximationOnIcc01_zeroEndpoints
  | solve | apply _root_.weierstrassApproximationOnIcc01_zeroEndpoints <;> assumption

#print axioms recovered_64

theorem recovered_65
    (f : Set.Icc (0 : ℝ) 1 → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ x : Set.Icc (0 : ℝ) 1,
      |p.eval x.1 - f x| ≤ ε := by
  first
  | exact _root_.weierstrassApproximationOnIcc01
  | solve | apply _root_.weierstrassApproximationOnIcc01 <;> assumption

#print axioms recovered_65

theorem recovered_66
    (a b : ℝ) (hab : a < b) (f : Set.Icc a b → ℝ) (hf : Continuous f) :
    ∀ ε > 0, ∃ p : Polynomial ℝ, ∀ y : Set.Icc a b, |p.eval y.1 - f y| ≤ ε := by
  first
  | exact _root_.weierstrassApproximationOnIcc_sup
  | solve | apply _root_.weierstrassApproximationOnIcc_sup <;> assumption

#print axioms recovered_66
end Section08
end Chap03



end Recovery_F_197fbd59c54b2657b99ee997
