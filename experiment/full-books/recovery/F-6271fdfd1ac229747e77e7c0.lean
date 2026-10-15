import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section01
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6271fdfd1ac229747e77e7c0

open LimitAlongSet


section Chap03
section Section01

/-  Definition 3.1: [Limiting value of a function] The limit of `f` at `x0` along `E` is
`L` if `x0` is an adherent point of `E` and for every `ε > 0` there exists `δ > 0` such
that for all `x ∈ E`, `dist x x0 < δ` implies `dist (f x) L < ε`. -/

def recovered_0
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) : Prop :=
  x0 ∈ closure E ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x : E, dist x.1 x0 < δ → dist (f x) L < ε

/-  Helper for Proposition 3.1: equivalence between unpunctured and punctured epsilon-delta conditions. -/

example : @recovered_0 = @_root_.LimitAlongSet.IsLimitAlong := rfl
#print axioms recovered_0

lemma recovered_1
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      dist x x0 < δ → dist (f x) (f x0) < ε) ↔
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε) := by
  first
  | exact _root_.helperForProp_3_1_unpuncturedEpsDelta_iff_punctured
  | solve | apply _root_.helperForProp_3_1_unpuncturedEpsDelta_iff_punctured <;> assumption

#print axioms recovered_1

lemma recovered_2
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    ContinuousAt f x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε := by
  first
  | exact _root_.helperForProp_3_1_continuousAt_iff_punctured
  | solve | apply _root_.helperForProp_3_1_continuousAt_iff_punctured <;> assumption

#print axioms recovered_2

theorem recovered_3
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    (ContinuousAt f x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε) ∧
    (Continuous f ↔
      ∀ x1 : X, ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x1 ∧ dist x x1 < δ → dist (f x) (f x1) < ε) := by
  first
  | exact _root_.continuousAt_iff_limit_and_continuous_iff_limit_all
  | solve | apply _root_.continuousAt_iff_limit_and_continuous_iff_limit_all <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    ContinuousAt (fun x : Real => x^2 - 4) 1 := by
  first
  | exact _root_.helperForExample_3_1_1_continuousAt_quadraticMinusFour
  | solve | apply _root_.helperForExample_3_1_1_continuousAt_quadraticMinusFour <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    IsLimitAlong (E := (Set.univ : Set Real))
      (f := fun x : (Set.univ : Set Real) => (x : Real)^2 - 4) 1 ((1 : Real)^2 - 4) ∧
    ((1 : Real)^2 - 4 = -3) := by
  first
  | exact _root_.limit_quadratic_minus_four_at_one
  | solve | apply _root_.limit_quadratic_minus_four_at_one <;> assumption

#print axioms recovered_5

def recovered_6
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : E,
    0 < dist x.1 x0 ∧ dist x.1 x0 < δ → dist (f x) L < ε

attribute [local instance] Classical.decEq

/-  Helper for Proposition 3.2: points in `E ∪ {x0}` distinct from `x0` lie in `E`. -/

example : @recovered_6 = @_root_.LimitAlongSet.IsLimitAlongPunctured := rfl
#print axioms recovered_6

lemma recovered_7
    {X : Type*} (E : Set X) (x0 x : X) (hx : x ∈ E ∪ ({x0} : Set X)) (hx0 : x ≠ x0) :
    x ∈ E := by
  first
  | exact _root_.LimitAlongSet.mem_of_mem_union_singleton_ne
  | solve | apply _root_.LimitAlongSet.mem_of_mem_union_singleton_ne <;> assumption

#print axioms recovered_7
abbrev helperForProposition_3_2_mem_of_mem_union_singleton_ne := @recovered_7

lemma recovered_8
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    IsLimitAlongPunctured E f x0 L := by
  first
  | exact _root_.helperForProposition_3_2_isLimitPunctured_of_subset_singleton
  | solve | apply _root_.helperForProposition_3_2_isLimitPunctured_of_subset_singleton <;> assumption

#print axioms recovered_8

lemma recovered_9
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    (∀ x : ℕ → E,
      Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
      (∀ n, (x n : X) ≠ x0) →
        Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) := by
  first
  | exact _root_.helperForProposition_3_2_seqCondition_of_subset_singleton
  | solve | apply _root_.helperForProposition_3_2_seqCondition_of_subset_singleton <;> assumption

#print axioms recovered_9

lemma recovered_10
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    (∀ V : Set Y, IsOpen V → L ∈ V →
      ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
        ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) := by
  first
  | exact _root_.helperForProposition_3_2_openCondition_of_subset_singleton
  | solve | apply _root_.helperForProposition_3_2_openCondition_of_subset_singleton <;> assumption

#print axioms recovered_10

noncomputable def recovered_11
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    {x : X // x ∈ E ∪ {x0}} → Y :=
  fun x =>
    if hx0 : (x : X) = x0 then
      L
    else
      f ⟨(x : X),
        helperForProposition_3_2_mem_of_mem_union_singleton_ne E x0 (x : X) x.property
          hx0⟩

/-  Helper for Proposition 3.2: points of `E ∪ {x0}` are equal to `x0` when `E ⊆ {x0}`. -/

example : @recovered_11 = @_root_.LimitAlongSet.limitExtension := rfl
#print axioms recovered_11

lemma recovered_12
    {X : Type*} (E : Set X) (x0 : X)
    (hE : E ⊆ ({x0} : Set X)) :
    ∀ x : {x : X // x ∈ E ∪ {x0}}, (x : X) = x0 := by
  first
  | exact _root_.helperForProposition_3_2_eq_x0_of_mem_union_singleton
  | solve | apply _root_.helperForProposition_3_2_eq_x0_of_mem_union_singleton <;> assumption

#print axioms recovered_12

lemma recovered_13
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (x : {x : X // x ∈ E ∪ {x0}})
    (hx : (x : X) = x0) :
    limitExtension E f x0 L x = L := by
  first
  | exact _root_.LimitAlongSet.limitExtension_eq_L_of_eq
  | solve | apply _root_.LimitAlongSet.limitExtension_eq_L_of_eq <;> assumption

#print axioms recovered_13

lemma recovered_14 {X : Type*} (E : Set X) (x0 : X) :
    x0 ∈ E ∪ {x0} := by
  first
  | exact _root_.LimitAlongSet.mem_union_singleton_self
  | solve | apply _root_.LimitAlongSet.mem_union_singleton_self <;> assumption

#print axioms recovered_14

lemma recovered_15
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ := by
  first
  | exact _root_.helperForProposition_3_2_continuousAt_limitExtension_of_subset_singleton
  | solve | apply _root_.helperForProposition_3_2_continuousAt_limitExtension_of_subset_singleton <;> assumption

#print axioms recovered_15

lemma recovered_16
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    IsLimitAlongPunctured E f x0 L ↔
      (∀ x : ℕ → E,
        Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
        (∀ n, (x n : X) ≠ x0) →
          Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) := by
  first
  | exact _root_.LimitAlongSet.IsLimitAlongPunctured_iff_sequence
  | solve | apply _root_.LimitAlongSet.IsLimitAlongPunctured_iff_sequence <;> assumption

#print axioms recovered_16

lemma recovered_17
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    IsLimitAlongPunctured E f x0 L ↔
      (∀ V : Set Y, IsOpen V → L ∈ V →
        ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
          ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) := by
  first
  | exact _root_.LimitAlongSet.IsLimitAlongPunctured_iff_open
  | solve | apply _root_.LimitAlongSet.IsLimitAlongPunctured_iff_open <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    ∃ (E : Set Real) (f : E → Real) (x0 L : Real),
      x0 ∈ closure E ∧
      IsLimitAlongPunctured E f x0 L ∧
      (∀ x : ℕ → E,
        Filter.Tendsto (fun n => (x n : Real)) Filter.atTop (nhds x0) →
        (∀ n, (x n : Real) ≠ x0) →
          Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) ∧
      (∀ V : Set Real, IsOpen V → L ∈ V →
        ∃ U : Set Real, IsOpen U ∧ x0 ∈ U ∧
          ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) ∧
      ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ ∧
      (∃ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ ∧ f ⟨x0, hx0E⟩ ≠ L) := by
  first
  | exact _root_.helperForProposition_3_2_counterexample_isolated_point
  | solve | apply _root_.helperForProposition_3_2_counterexample_isolated_point <;> assumption

#print axioms recovered_18

lemma recovered_19
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hx0cl : x0 ∈ closure (E \ {x0})) :
    IsLimitAlongPunctured E f x0 L →
    ∀ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ → f ⟨x0, hx0E⟩ = L := by
  exact LimitAlongSet.value_eq_of_puncturedLimit_and_continuousAt (X := X) (Y := Y) E f x0 L hx0cl

#print axioms recovered_19

theorem recovered_20
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) :
    x0 ∈ closure E →
      ((IsLimitAlongPunctured E f x0 L) ↔
        (∀ x : ℕ → E,
          Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
          (∀ n, (x n : X) ≠ x0) →
            Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L))) ∧
      ((∀ x : ℕ → E,
          Filter.Tendsto (fun n => (x n : X)) Filter.atTop (nhds x0) →
          (∀ n, (x n : X) ≠ x0) →
            Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds L)) ↔
        (∀ V : Set Y, IsOpen V → L ∈ V →
          ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
            ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V)) ∧
      ((∀ V : Set Y, IsOpen V → L ∈ V →
          ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
            ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) ↔
        (ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ ∧
          (x0 ∈ closure (E \ {x0}) →
            ∀ hx0E : x0 ∈ E, ContinuousAt f ⟨x0, hx0E⟩ → f ⟨x0, hx0E⟩ = L))) := by
  first
  | exact _root_.LimitAlongSet.limit_along_equiv_sequence_open_continuous
  | solve | apply _root_.LimitAlongSet.limit_along_equiv_sequence_open_continuous <;> assumption

#print axioms recovered_20

theorem recovered_21
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L M : Y)
    (hL : IsLimitAlong E f x0 L) (hM : IsLimitAlong E f x0 M) :
    L = M := by
  exact _root_.LimitAlongSet.limit_along_unique (X := X) (Y := Y) E f x0 L M hL hM

#print axioms recovered_21
end Section01
end Chap03



end Recovery_F_6271fdfd1ac229747e77e7c0
