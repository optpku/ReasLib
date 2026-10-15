import Lean
import Mathlib
import Analysis2_Tao_2022.Chap06.section06_part1
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d474a2c95ea9ad81cecfa70e



section Chap06
section Section06

/-  A self-map `f : X → X` is a contraction if it is 1-Lipschitz. -/

def recovered_0 {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∀ x y : X, dist (f x) (f y) ≤ dist x y

/-  A self-map `f : X → X` is a strict contraction if it has a contraction constant `c` with `0 < c < 1`. -/

example : @recovered_0 = @_root_.IsContraction := rfl
#print axioms recovered_0

def recovered_1 {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y

/-  A real number `c` is a contraction constant of `f` if `0 < c < 1` and `dist (f x) (f y) ≤ c * dist x y` for all `x,y`. -/

example : @recovered_1 = @_root_.IsStrictContraction := rfl
#print axioms recovered_1

def recovered_2 {X : Type*} [MetricSpace X] (f : X → X) (c : ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y

/-  Definition 6.13 (Contraction and strict contraction):
(i) `f` is a contraction iff `dist (f x) (f y) ≤ dist x y` for all `x,y`.
(ii) `f` is a strict contraction iff there exists `c` with `0 < c < 1` such that
`dist (f x) (f y) ≤ c * dist x y` for all `x,y`; such a `c` is a contraction constant. -/

example : @recovered_2 = @_root_.IsContractionConstant := rfl
#print axioms recovered_2

theorem recovered_3
    {X : Type*} [MetricSpace X] (f : X → X) :
    (IsContraction f ↔ ∀ x y : X, dist (f x) (f y) ≤ dist x y) ∧
      (IsStrictContraction f ↔ ∃ c : ℝ, IsContractionConstant f c) := by
  first
  | exact _root_.definition_6_13
  | solve | apply _root_.definition_6_13 <;> assumption

#print axioms recovered_3

theorem recovered_4
    {a b : ℝ} (f : ℝ → ℝ)
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, |deriv f x| ≤ (1 : ℝ)) :
    (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y|) ∧
      IsContraction (Set.MapsTo.restrict f (Set.Icc a b) (Set.Icc a b) hmaps) := by
  first
  | exact _root_.deriv_bound_one_on_interval_implies_nonexpanding
  | solve | apply _root_.deriv_bound_one_on_interval_implies_nonexpanding <;> assumption

#print axioms recovered_4

theorem recovered_5
    {a b : ℝ} (f : ℝ → ℝ)
    (hdiff : DifferentiableOn ℝ f (Set.Icc a b))
    (hcontract : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ |x - y|) :
    ∀ x ∈ Set.Icc a b, |derivWithin f (Set.Icc a b) x| ≤ (1 : ℝ) := by
  first
  | exact _root_.contraction_on_interval_implies_deriv_bound_one
  | solve | apply _root_.contraction_on_interval_implies_deriv_bound_one <;> assumption

#print axioms recovered_5

lemma recovered_6
    {X : Type*} [MetricSpace X] (f : X → X)
    (hcontract : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y := by
  first
  | exact _root_.helperForProposition_6_15_unpack_nonneg_bound
  | solve | apply _root_.helperForProposition_6_15_unpack_nonneg_bound <;> assumption

#print axioms recovered_6

lemma recovered_7
    {X : Type*} [MetricSpace X] (f : X → X)
    (hbound : ∃ c : ℝ, 0 ≤ c ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃ K : NNReal, LipschitzWith K f := by
  first
  | exact _root_.helperForProposition_6_15_lipschitzWith_of_real_contraction_bound
  | solve | apply _root_.helperForProposition_6_15_lipschitzWith_of_real_contraction_bound <;> assumption

#print axioms recovered_7

lemma recovered_8
    {X : Type*} [MetricSpace X] (f : X → X)
    (hlip : ∃ K : NNReal, LipschitzWith K f) :
    Continuous f := by
  first
  | exact _root_.helperForProposition_6_15_continuous_of_exists_lipschitzWith
  | solve | apply _root_.helperForProposition_6_15_continuous_of_exists_lipschitzWith <;> assumption

#print axioms recovered_8

theorem recovered_9
    {X : Type*} [MetricSpace X] (f : X → X)
    (hcontract : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    (∃ K : NNReal, LipschitzWith K f) ∧ Continuous f := by
  first
  | exact _root_.contraction_has_lipschitz_and_continuous
  | solve | apply _root_.contraction_has_lipschitz_and_continuous <;> assumption

#print axioms recovered_9

def recovered_10 {X : Type*} (f : X → X) (x : X) : Prop :=
  f x = x

/-  Helper for Theorem 6.7: convert a real-valued contraction bound with
`0 ≤ c < 1` into `ContractingWith` with an `NNReal` constant. -/

example : @recovered_10 = @_root_.IsFixedPoint := rfl
#print axioms recovered_10

lemma recovered_11
    {X : Type*} [MetricSpace X] (f : X → X)
    (hstrict : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃ K : NNReal, ContractingWith K f := by
  first
  | exact _root_.helperForTheorem_6_7_contractingWith_of_nonneg_constant
  | solve | apply _root_.helperForTheorem_6_7_contractingWith_of_nonneg_constant <;> assumption

#print axioms recovered_11

lemma recovered_12
    {X : Type*} [MetricSpace X] {f : X → X} {K : NNReal}
    (hfK : ContractingWith K f) {x y : X}
    (hx : IsFixedPoint f x) (hy : IsFixedPoint f y) :
    x = y := by
  first
  | exact _root_.helperForTheorem_6_7_fixedPoint_eq_of_contractingWith
  | solve | apply _root_.helperForTheorem_6_7_fixedPoint_eq_of_contractingWith <;> assumption

#print axioms recovered_12

lemma recovered_13
    {X : Type*} [MetricSpace X] [Nonempty X] [CompleteSpace X]
    {f : X → X} {K : NNReal} (hfK : ContractingWith K f) :
    ∃! x : X, IsFixedPoint f x := by
  first
  | exact _root_.helperForTheorem_6_7_existsUnique_fixedPoint_of_contractingWith
  | solve | apply _root_.helperForTheorem_6_7_existsUnique_fixedPoint_of_contractingWith <;> assumption

#print axioms recovered_13

theorem recovered_14
    {X : Type*} [MetricSpace X] (f : X → X)
    (hstrict : ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    (∀ x y : X, IsFixedPoint f x → IsFixedPoint f y → x = y) ∧
      (Nonempty X → CompleteSpace X → ∃! x : X, IsFixedPoint f x) := by
  first
  | exact _root_.contraction_mapping_theorem_6_7
  | solve | apply _root_.contraction_mapping_theorem_6_7 <;> assumption

#print axioms recovered_14

lemma recovered_15
    {X : Type*} [MetricSpace X]
    (f g : X → X) (c : ℝ) (x0 y0 : X) (ε : ℝ)
    (hf : IsContractionConstant f c)
    (hx0 : IsFixedPoint f x0)
    (hy0 : IsFixedPoint g y0)
    (hclose : ∀ x : X, dist (f x) (g x) ≤ ε) :
    dist x0 y0 ≤ ε + c * dist x0 y0 := by
  first
  | exact _root_.helperForProposition_6_16_dist_le_eps_add_c_mul_dist
  | solve | apply _root_.helperForProposition_6_16_dist_le_eps_add_c_mul_dist <;> assumption

#print axioms recovered_15

lemma recovered_16
    {X : Type*} [MetricSpace X]
    (f g : X → X) (c' : ℝ) (x0 y0 : X) (ε : ℝ)
    (hg : IsContractionConstant g c')
    (hx0 : IsFixedPoint f x0)
    (hy0 : IsFixedPoint g y0)
    (hclose : ∀ x : X, dist (f x) (g x) ≤ ε) :
    dist x0 y0 ≤ ε + c' * dist x0 y0 := by
  first
  | exact _root_.helperForProposition_6_16_dist_le_eps_add_cprime_mul_dist
  | solve | apply _root_.helperForProposition_6_16_dist_le_eps_add_cprime_mul_dist <;> assumption

#print axioms recovered_16

lemma recovered_17
    (d ε a : ℝ) (ha1 : a < 1) (hd : d ≤ ε + a * d) :
    d ≤ ε / (1 - a) := by
  first
  | exact _root_.helperForProposition_6_16_le_div_one_sub_of_le_add_mul
  | solve | apply _root_.helperForProposition_6_16_le_div_one_sub_of_le_add_mul <;> assumption

#print axioms recovered_17

lemma recovered_18
    (d ε c c' : ℝ)
    (h1 : d ≤ ε / (1 - c))
    (h2 : d ≤ ε / (1 - c')) :
    d ≤ ε / (1 - min c c') := by
  first
  | exact _root_.helperForProposition_6_16_min_case_finish
  | solve | apply _root_.helperForProposition_6_16_min_case_finish <;> assumption

#print axioms recovered_18

theorem recovered_19
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f g : X → X) (c c' : ℝ) (x0 y0 : X) (ε : ℝ)
    (hf : IsContractionConstant f c)
    (hg : IsContractionConstant g c')
    (hx0 : IsFixedPoint f x0)
    (hy0 : IsFixedPoint g y0)
    (hε : 0 < ε)
    (hclose : ∀ x : X, dist (f x) (g x) ≤ ε) :
    dist x0 y0 ≤ ε / (1 - min c c') := by
  first
  | exact _root_.fixed_point_distance_le_of_uniformly_close_strict_contractions
  | solve | apply _root_.fixed_point_distance_le_of_uniformly_close_strict_contractions <;> assumption

#print axioms recovered_19

lemma recovered_20
    {X : Type*} [MetricSpace X] (f : X → X)
    (hcontract : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃ K : NNReal, ContractingWith K f := by
  first
  | exact _root_.helperForTheorem_6_6_contractingWith_of_real_constant
  | solve | apply _root_.helperForTheorem_6_6_contractingWith_of_real_constant <;> assumption

#print axioms recovered_20

lemma recovered_21
    {X : Type*} (f : X → X) (x : X) :
    IsFixedPoint f x ↔ Function.IsFixedPt f x := by
  first
  | exact _root_.helperForTheorem_6_6_isFixedPoint_iff_isFixedPt
  | solve | apply _root_.helperForTheorem_6_6_isFixedPoint_iff_isFixedPt <;> assumption

#print axioms recovered_21

lemma recovered_22
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {K : NNReal} (hfK : ContractingWith K f) :
    ∀ y : X, IsFixedPoint f y → y = ContractingWith.fixedPoint f hfK := by
  first
  | exact _root_.helperForTheorem_6_6_unique_at_mathlib_fixedPoint
  | solve | apply _root_.helperForTheorem_6_6_unique_at_mathlib_fixedPoint <;> assumption

#print axioms recovered_22

lemma recovered_23
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {f : X → X} {K : NNReal} (hfK : ContractingWith K f) :
    ∀ x0 : X,
      Filter.Tendsto (fun n : ℕ => Nat.iterate f n x0) Filter.atTop
        (nhds (ContractingWith.fixedPoint f hfK)) := by
  first
  | exact _root_.helperForTheorem_6_6_tendsto_nat_iterate_fixedPoint
  | solve | apply _root_.helperForTheorem_6_6_tendsto_nat_iterate_fixedPoint <;> assumption

#print axioms recovered_23

theorem recovered_24
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (f : X → X)
    (hcontract : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ x y : X, dist (f x) (f y) ≤ c * dist x y) :
    ∃ xstar : X,
      IsFixedPoint f xstar ∧
        (∀ y : X, IsFixedPoint f y → y = xstar) ∧
          ∀ x0 : X,
            Filter.Tendsto (fun n : ℕ => Nat.iterate f n x0) Filter.atTop (nhds xstar) := by
  first
  | exact _root_.banach_fixed_point_theorem
  | solve | apply _root_.banach_fixed_point_theorem <;> assumption

#print axioms recovered_24
end Section06
end Chap06



end Recovery_F_d474a2c95ea9ad81cecfa70e
