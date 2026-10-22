import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section01
import ReasLib.Analysis.MetricSpace.Continuity
import ReasLib.Analysis.MetricSpace.LimitAlongSet
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6271fdfd1ac229747e77e7c0

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name

open LimitAlongSet


section Chap03
section Section01

                                                                                        
                                                                                       
                                                                    

def recovered_0
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) : Prop :=
  x0 ∈ closure E ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x : E, dist x.1 x0 < δ → dist (f x) L < ε

                                                                                                          

example : @recovered_0 = (by first | exact @_root_.LimitAlongSet.IsLimitAlong | (apply _root_.LimitAlongSet.IsLimitAlong <;> assumption) | (intros; apply _root_.LimitAlongSet.IsLimitAlong <;> assumption)) := rfl
#print axioms recovered_0

lemma recovered_1
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      dist x x0 < δ → dist (f x) (f x0) < ε) ↔
    (∀ ε > 0, ∃ δ > 0, ∀ x : X,
      0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε) := by
  first
  | exact _root_.Metric.epsDelta_self_iff_punctured
  | exact _root_.Metric.epsDelta_self_iff_punctured (X := X) (Y := Y) (f := f) (x0 := x0)
  | solve | apply _root_.Metric.epsDelta_self_iff_punctured <;> assumption
  | solve | symm; apply _root_.Metric.epsDelta_self_iff_punctured <;> assumption

#print axioms recovered_1

lemma recovered_2
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (x0 : X) :
    ContinuousAt f x0 ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x : X,
        0 < dist x x0 ∧ dist x x0 < δ → dist (f x) (f x0) < ε := by
  first
  | exact _root_.Metric.continuousAt_iff_punctured
  | exact _root_.Metric.continuousAt_iff_punctured (X := X) (Y := Y) (f := f) (x0 := x0)
  | solve | apply _root_.Metric.continuousAt_iff_punctured <;> assumption
  | solve | symm; apply _root_.Metric.continuousAt_iff_punctured <;> assumption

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
  | exact _root_.continuousAt_iff_limit_and_continuous_iff_limit_all (X := X) (Y := Y) (f := f) (x0 := x0)
  | solve | apply _root_.continuousAt_iff_limit_and_continuous_iff_limit_all <;> assumption
  | solve | symm; apply _root_.continuousAt_iff_limit_and_continuous_iff_limit_all <;> assumption

#print axioms recovered_3

lemma recovered_4 :
    ContinuousAt (fun x : Real => x^2 - 4) 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section01.0.helperForExample_3_1_1_continuousAt_quadraticMinusFour")
  | solve | apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section01.0.helperForExample_3_1_1_continuousAt_quadraticMinusFour") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.Analysis2_Tao_2022.Chap03.section01.0.helperForExample_3_1_1_continuousAt_quadraticMinusFour") <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    IsLimitAlong (E := (Set.univ : Set Real))
      (f := fun x : (Set.univ : Set Real) => (x : Real)^2 - 4) 1 ((1 : Real)^2 - 4) ∧
    ((1 : Real)^2 - 4 = -3) := by
  first
  | exact _root_.limit_quadratic_minus_four_at_one
  | solve | apply _root_.limit_quadratic_minus_four_at_one <;> assumption
  | solve | symm; apply _root_.limit_quadratic_minus_four_at_one <;> assumption

#print axioms recovered_5

def recovered_6
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : E,
    0 < dist x.1 x0 ∧ dist x.1 x0 < δ → dist (f x) L < ε

attribute [local instance] Classical.decEq

                                                                                      

example : @recovered_6 = (by first | exact @_root_.LimitAlongSet.IsLimitAlongPunctured | (apply _root_.LimitAlongSet.IsLimitAlongPunctured <;> assumption) | (intros; apply _root_.LimitAlongSet.IsLimitAlongPunctured <;> assumption)) := rfl
#print axioms recovered_6

lemma recovered_7
    {X : Type*} (E : Set X) (x0 x : X) (hx : x ∈ E ∪ ({x0} : Set X)) (hx0 : x ≠ x0) :
    x ∈ E := by
  first
  | exact _root_.LimitAlongSet.mem_of_mem_union_singleton_ne
  | exact _root_.LimitAlongSet.mem_of_mem_union_singleton_ne (X := X) (E := E) (x0 := x0) (x := x) (hx := hx) (hx0 := hx0)
  | solve | apply _root_.LimitAlongSet.mem_of_mem_union_singleton_ne <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.mem_of_mem_union_singleton_ne <;> assumption

#print axioms recovered_7
alias «helperForProposition_3_2_mem_of_mem_union_singleton_ne» := recovered_7

lemma recovered_8
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    IsLimitAlongPunctured E f x0 L := by
  first
  | exact _root_.LimitAlongSet.IsLimitAlongPunctured.of_subset_singleton
  | exact _root_.LimitAlongSet.IsLimitAlongPunctured.of_subset_singleton (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L) (hE := hE)
  | solve | apply _root_.LimitAlongSet.IsLimitAlongPunctured.of_subset_singleton <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.IsLimitAlongPunctured.of_subset_singleton <;> assumption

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
  | exact _root_.LimitAlongSet.sequence_condition_of_subset_singleton
  | exact _root_.LimitAlongSet.sequence_condition_of_subset_singleton (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L) (hE := hE)
  | solve | apply _root_.LimitAlongSet.sequence_condition_of_subset_singleton <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.sequence_condition_of_subset_singleton <;> assumption

#print axioms recovered_9

lemma recovered_10
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    (∀ V : Set Y, IsOpen V → L ∈ V →
      ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧
        ∀ x : E, x.1 ∈ U → x.1 ≠ x0 → f x ∈ V) := by
  first
  | exact _root_.LimitAlongSet.open_condition_of_subset_singleton
  | exact _root_.LimitAlongSet.open_condition_of_subset_singleton (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L) (hE := hE)
  | solve | apply _root_.LimitAlongSet.open_condition_of_subset_singleton <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.open_condition_of_subset_singleton <;> assumption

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

                                                                                          

example : @recovered_11 = (by first | exact @_root_.LimitAlongSet.limitExtension | (apply _root_.LimitAlongSet.limitExtension <;> assumption) | (intros; apply _root_.LimitAlongSet.limitExtension <;> assumption)) := rfl
#print axioms recovered_11

lemma recovered_12
    {X : Type*} (E : Set X) (x0 : X)
    (hE : E ⊆ ({x0} : Set X)) :
    ∀ x : {x : X // x ∈ E ∪ {x0}}, (x : X) = x0 := by
  first
  | exact _root_.LimitAlongSet.limitExtension_domain_eq_of_subset_singleton
  | exact _root_.LimitAlongSet.limitExtension_domain_eq_of_subset_singleton (X := X) (E := E) (x0 := x0) (hE := hE)
  | solve | apply _root_.LimitAlongSet.limitExtension_domain_eq_of_subset_singleton <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.limitExtension_domain_eq_of_subset_singleton <;> assumption

#print axioms recovered_12

lemma recovered_13
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (x : {x : X // x ∈ E ∪ {x0}})
    (hx : (x : X) = x0) :
    limitExtension E f x0 L x = L := by
  first
  | exact _root_.LimitAlongSet.limitExtension_eq_L_of_eq
  | exact _root_.LimitAlongSet.limitExtension_eq_L_of_eq (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L) (x := x) (hx := hx)
  | solve | apply _root_.LimitAlongSet.limitExtension_eq_L_of_eq <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.limitExtension_eq_L_of_eq <;> assumption

#print axioms recovered_13

lemma recovered_14 {X : Type*} (E : Set X) (x0 : X) :
    x0 ∈ E ∪ {x0} := by
  first
  | exact _root_.LimitAlongSet.mem_union_singleton_self
  | exact _root_.LimitAlongSet.mem_union_singleton_self (X := X) (E := E) (x0 := x0)
  | solve | apply _root_.LimitAlongSet.mem_union_singleton_self <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.mem_union_singleton_self <;> assumption

#print axioms recovered_14

lemma recovered_15
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (E : Set X) (f : E → Y) (x0 : X) (L : Y)
    (hE : E ⊆ ({x0} : Set X)) :
    ContinuousAt (limitExtension E f x0 L) ⟨x0, mem_union_singleton_self E x0⟩ := by
  first
  | exact _root_.LimitAlongSet.continuousAt_limitExtension_of_subset_singleton
  | exact _root_.LimitAlongSet.continuousAt_limitExtension_of_subset_singleton (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L) (hE := hE)
  | solve | apply _root_.LimitAlongSet.continuousAt_limitExtension_of_subset_singleton <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.continuousAt_limitExtension_of_subset_singleton <;> assumption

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
  | exact _root_.LimitAlongSet.IsLimitAlongPunctured_iff_sequence (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L)
  | solve | apply _root_.LimitAlongSet.IsLimitAlongPunctured_iff_sequence <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.IsLimitAlongPunctured_iff_sequence <;> assumption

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
  | exact _root_.LimitAlongSet.IsLimitAlongPunctured_iff_open (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L)
  | solve | apply _root_.LimitAlongSet.IsLimitAlongPunctured_iff_open <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.IsLimitAlongPunctured_iff_open <;> assumption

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
  | solve | symm; apply _root_.helperForProposition_3_2_counterexample_isolated_point <;> assumption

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
  | exact _root_.LimitAlongSet.limit_along_equiv_sequence_open_continuous (X := X) (Y := Y) (E := E) (f := f) (x0 := x0) (L := L)
  | solve | apply _root_.LimitAlongSet.limit_along_equiv_sequence_open_continuous <;> assumption
  | solve | symm; apply _root_.LimitAlongSet.limit_along_equiv_sequence_open_continuous <;> assumption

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
