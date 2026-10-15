import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section01
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_1047aa97f8a39da00c3172e2



section Chap02
section Section01

/-  Definition 2.1 (Continuous functions): (i) For `x0 ∈ X`, `f` is continuous at `x0` if for every
`ε > 0` there exists `δ > 0` such that for all `x ∈ X`, `d_X x x0 < δ` implies
`d_Y (f x) (f x0) < ε`. (ii) `f` is continuous on `X` if it is continuous at every `x ∈ X`. -/

abbrev recovered_0 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) : Prop :=
  ContinuousAt f x0

/-  A function between metric spaces is continuous if it is continuous at every point. -/

example : @recovered_0 = @_root_.IsContinuousAt := rfl
#print axioms recovered_0

abbrev recovered_1 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAt f x

/-  Proposition 2.1: Let `X` be a topological space and let `f : X → ℝ` be continuous. Define
`f^2 : X → ℝ` by `f^2 x := (f x)^2`. Then `f^2` is continuous. -/

example : @recovered_1 = @_root_.IsContinuous := rfl
#print axioms recovered_1

theorem recovered_2 {X : Type*} [TopologicalSpace X] (f : X → ℝ) :
    Continuous f → Continuous (fun x => (f x) ^ 2) := by
  first
  | exact _root_.continuous_sq_of_continuous
  | solve | apply _root_.continuous_sq_of_continuous <;> assumption

#print axioms recovered_2

lemma recovered_3
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) :
    IsContinuousAt f x0 ↔
      ∀ V : Set Y, IsOpen V → f x0 ∈ V →
        ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧ f '' U ⊆ V := by
  first
  | exact _root_.helperForTheorem_2_1_openImage_iff_continuousAt
  | solve | apply _root_.helperForTheorem_2_1_openImage_iff_continuousAt <;> assumption

#print axioms recovered_3

theorem recovered_4
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (x0 : X) :
    (IsContinuousAt f x0 ↔
      ∀ x : ℕ → X, Filter.Tendsto x Filter.atTop (nhds x0) →
        Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0))) ∧
    (IsContinuousAt f x0 ↔
      ∀ V : Set Y, IsOpen V → f x0 ∈ V →
        ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧ f '' U ⊆ V) := by
  first
  | exact _root_.continuity_preserves_convergence
  | solve | apply _root_.continuity_preserves_convergence <;> assumption

#print axioms recovered_4

theorem recovered_5 {X : Type*} [MetricSpace X] (E : Set X) :
    IsContinuous (Subtype.val : E → X) := by
  first
  | exact _root_.isContinuous_inclusion_subtype
  | solve | apply _root_.isContinuous_inclusion_subtype <;> assumption

#print axioms recovered_5

lemma recovered_6
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    IsContinuous f ↔ Continuous f := by
  first
  | exact _root_.helperForTheorem_2_2_isContinuous_iff_continuous
  | solve | apply _root_.helperForTheorem_2_2_isContinuous_iff_continuous <;> assumption

#print axioms recovered_6

theorem recovered_7
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) :
    (IsContinuous f ↔
      ∀ x0 : X, ∀ x : ℕ → X, Filter.Tendsto x Filter.atTop (nhds x0) →
        Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x0))) ∧
    (IsContinuous f ↔
      ∀ V : Set Y, IsOpen V → IsOpen (f ⁻¹' V)) ∧
    (IsContinuous f ↔
      ∀ F : Set Y, IsClosed F → IsClosed (f ⁻¹' F)) := by
  first
  | exact _root_.continuous_iff_sequential_iff_preimage_open_iff_preimage_closed
  | solve | apply _root_.continuous_iff_sequential_iff_preimage_open_iff_preimage_closed <;> assumption

#print axioms recovered_7

lemma recovered_8
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) (x0 : E) :
    IsContinuousAt f x0 → IsContinuousAt (fun x : E => f x) x0 := by
  first
  | exact _root_.helperForProposition_2_3_restrict_isContinuousAt
  | solve | apply _root_.helperForProposition_2_3_restrict_isContinuousAt <;> assumption

#print axioms recovered_8

lemma recovered_9
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) :
    IsContinuous f → IsContinuous (fun x : E => f x) := by
  first
  | exact _root_.helperForProposition_2_3_restrict_isContinuous
  | solve | apply _root_.helperForProposition_2_3_restrict_isContinuous <;> assumption

#print axioms recovered_9

theorem recovered_10
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set X) :
    (∀ x0 : E, IsContinuousAt f x0 → IsContinuousAt (fun x : E => f x) x0) ∧
    (IsContinuous f → IsContinuous (fun x : E => f x)) := by
  first
  | exact _root_.continuous_restrict_of_continuous
  | solve | apply _root_.continuous_restrict_of_continuous <;> assumption

#print axioms recovered_10

theorem recovered_11
    {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] :
    (∀ (f : X → Y) (g : Y → Z) (x0 : X),
      IsContinuousAt f x0 → IsContinuousAt g (f x0) →
        IsContinuousAt (fun x => g (f x)) x0) ∧
    (∀ (f : X → Y) (g : Y → Z),
      IsContinuous f → IsContinuous g → IsContinuous (fun x => g (f x))) := by
  first
  | exact _root_.continuity_preserved_by_composition
  | solve | apply _root_.continuity_preserved_by_composition <;> assumption

#print axioms recovered_11

theorem recovered_12
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) (E : Set Y)
    (hE : ∀ x, f x ∈ E) (x0 : X) :
    IsContinuousAt f x0 ↔ IsContinuousAt (Set.codRestrict f E hE) x0 := by
  first
  | exact _root_.continuousAt_codomainRestrict_iff
  | solve | apply _root_.continuousAt_codomainRestrict_iff <;> assumption

#print axioms recovered_12
end Section01
end Chap02



end Recovery_F_1047aa97f8a39da00c3172e2
