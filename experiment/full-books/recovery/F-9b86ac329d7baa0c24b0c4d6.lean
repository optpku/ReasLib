import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section04
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_9b86ac329d7baa0c24b0c4d6



section Chap03
section Section04

/-  Definition 3.5 (Space of bounded functions): for metric spaces `X` and `Y`, define
`B(X → Y)` as the set of functions `f : X → Y` for which there exist `y0 : Y` and
`M < ∞` such that `dist (f x) y0 ≤ M` for all `x : X`. -/

def recovered_0 (X Y : Type*) [MetricSpace Y] : Set (X -> Y) :=
  {f : X -> Y | ∃ y0 : Y, ∃ M : ℝ, ∀ x : X, dist (f x) y0 <= M}

attribute [local instance] Classical.propDecidable

/-  Definition 3.6: [Uniform (supremum) metric] If `X` is nonempty, define
`d_∞(f,g) = sup_{x ∈ X} dist (f x) (g x)` for `f,g ∈ B(X → Y)`; if `X` is empty, set
`d_∞(f,g) = 0` for all `f,g ∈ B(X → Y)`. -/

example : @recovered_0 = @_root_.boundedFunctionSpace := rfl
#print axioms recovered_0

noncomputable def recovered_1 (X Y : Type*) [MetricSpace Y]
    (f g : {f : X → Y // f ∈ boundedFunctionSpace X Y}) : ℝ :=
  if _ : IsEmpty X then 0 else
    sSup (Set.range (fun x : X => dist (f.1 x) (g.1 x)))

/-  Definition 3.7 [Bounded continuous functions]: for metric spaces `X` and `Y`, define
`C(X → Y)` as the set of bounded functions `f : X → Y` that are continuous. -/

example : @recovered_1 = @_root_.uniformSupMetric := rfl
#print axioms recovered_1

def recovered_2 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    Set (X → Y) :=
  {f : X → Y | f ∈ boundedFunctionSpace X Y ∧ Continuous f}

/-  The unit interval as a subtype of `ℝ`. -/

example : @recovered_2 = @_root_.boundedContinuousFunctionSpace := rfl
#print axioms recovered_2

abbrev recovered_3 : Type := {x : ℝ // x ∈ Set.Icc (0:ℝ) 1}

/-  The function `x ↦ 2x` on the unit interval is bounded. -/

example : @recovered_3 = @_root_.unitIntervalSubtype := rfl
#print axioms recovered_3

lemma recovered_4 :
    (fun x : unitIntervalSubtype => (2:ℝ) * x.1) ∈
      boundedFunctionSpace unitIntervalSubtype ℝ := by
  first
  | exact _root_.doubleOnUnitInterval_bounded
  | solve | apply _root_.doubleOnUnitInterval_bounded <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    (fun x : unitIntervalSubtype => (3:ℝ) * x.1) ∈
      boundedFunctionSpace unitIntervalSubtype ℝ := by
  first
  | exact _root_.tripleOnUnitInterval_bounded
  | solve | apply _root_.tripleOnUnitInterval_bounded <;> assumption

#print axioms recovered_5

def recovered_6 :
    {f : unitIntervalSubtype -> ℝ // f ∈ boundedFunctionSpace unitIntervalSubtype ℝ} :=
  ⟨fun x : unitIntervalSubtype => (2:ℝ) * x.1, doubleOnUnitInterval_bounded⟩

/-  The function `x ↦ 3x` on the unit interval, as an element of the bounded function space. -/

example : @recovered_6 = @_root_.doubleOnUnitInterval := rfl
#print axioms recovered_6

def recovered_7 :
    {f : unitIntervalSubtype -> ℝ // f ∈ boundedFunctionSpace unitIntervalSubtype ℝ} :=
  ⟨fun x : unitIntervalSubtype => (3:ℝ) * x.1, tripleOnUnitInterval_bounded⟩

/-  Helper for Example 3.4.3: the unit interval subtype is nonempty. -/

example : @recovered_7 = @_root_.tripleOnUnitInterval := rfl
#print axioms recovered_7

lemma recovered_8 :
    ¬ IsEmpty unitIntervalSubtype := by
  first
  | exact _root_.helperForExample_3_4_3_not_isEmpty_unitIntervalSubtype
  | solve | apply _root_.helperForExample_3_4_3_not_isEmpty_unitIntervalSubtype <;> assumption

#print axioms recovered_8

lemma recovered_9 :
    ∀ x : unitIntervalSubtype, dist ((2:ℝ) * x.1) ((3:ℝ) * x.1) = x.1 := by
  first
  | exact _root_.helperForExample_3_4_3_dist_double_triple
  | solve | apply _root_.helperForExample_3_4_3_dist_double_triple <;> assumption

#print axioms recovered_9

lemma recovered_10 :
    Set.range (fun x : unitIntervalSubtype => x.1) = Set.Icc (0:ℝ) 1 := by
  first
  | exact _root_.helperForExample_3_4_3_range_coe_unitIntervalSubtype
  | solve | apply _root_.helperForExample_3_4_3_range_coe_unitIntervalSubtype <;> assumption

#print axioms recovered_10

lemma recovered_11 :
    uniformSupMetric unitIntervalSubtype ℝ doubleOnUnitInterval tripleOnUnitInterval = 1 := by
  first
  | exact _root_.uniformSupMetric_double_triple_unitInterval
  | solve | apply _root_.uniformSupMetric_double_triple_unitInterval <;> assumption

#print axioms recovered_11

lemma recovered_12
    {X Y : Type*} [MetricSpace Y]
    (f g : {f : X → Y // f ∈ boundedFunctionSpace X Y}) :
    BddAbove (Set.range (fun x : X => dist (f.1 x) (g.1 x))) := by
  first
  | exact _root_.helperForProposition_3_4_4_bddAbove_dist_range
  | solve | apply _root_.helperForProposition_3_4_4_bddAbove_dist_range <;> assumption

#print axioms recovered_12

lemma recovered_13
    {X Y : Type*} [MetricSpace Y] (hX : ¬ IsEmpty X)
    (f g : {f : X → Y // f ∈ boundedFunctionSpace X Y}) (x : X) :
    dist (f.1 x) (g.1 x) ≤ uniformSupMetric X Y f g := by
  first
  | exact _root_.helperForProposition_3_4_4_dist_le_uniformSupMetric
  | solve | apply _root_.helperForProposition_3_4_4_dist_le_uniformSupMetric <;> assumption

#print axioms recovered_13

lemma recovered_14
    {X Y : Type*} [MetricSpace Y] (hX : ¬ IsEmpty X)
    (f g : {f : X → Y // f ∈ boundedFunctionSpace X Y}) (R : ℝ)
    (hR : ∀ x : X, dist (f.1 x) (g.1 x) ≤ R) :
    uniformSupMetric X Y f g ≤ R := by
  first
  | exact _root_.helperForProposition_3_4_4_uniformSupMetric_le_of_forall_dist_le
  | solve | apply _root_.helperForProposition_3_4_4_uniformSupMetric_le_of_forall_dist_le <;> assumption

#print axioms recovered_14

lemma recovered_15
    {X Y : Type*} [MetricSpace Y]
    (f g : {f : X → Y // f ∈ boundedFunctionSpace X Y}) :
    0 ≤ uniformSupMetric X Y f g := by
  first
  | exact _root_.helperForProposition_3_4_4_uniformSupMetric_nonneg
  | solve | apply _root_.helperForProposition_3_4_4_uniformSupMetric_nonneg <;> assumption

#print axioms recovered_15

theorem recovered_16
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (fseq : ℕ → {f : X → Y // f ∈ boundedFunctionSpace X Y})
    (f : {f : X → Y // f ∈ boundedFunctionSpace X Y}) :
    (Filter.Tendsto (fun n => uniformSupMetric X Y (fseq n) f)
      Filter.atTop (nhds (0 : ℝ))) ↔
      TendstoUniformly (fun n => (fseq n).1) f.1 Filter.atTop := by
  first
  | exact _root_.tendsto_uniformSupMetric_iff_uniformlyConvergent
  | solve | apply _root_.tendsto_uniformSupMetric_iff_uniformlyConvergent <;> assumption

#print axioms recovered_16

theorem recovered_17
    (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    boundedContinuousFunctionSpace X Y ⊆ boundedFunctionSpace X Y := by
  first
  | exact _root_.boundedContinuousFunctionSpace_subset_boundedFunctionSpace
  | solve | apply _root_.boundedContinuousFunctionSpace_subset_boundedFunctionSpace <;> assumption

#print axioms recovered_17

theorem recovered_18
    (X Y : Type*) [MetricSpace X] [MetricSpace Y] [CompleteSpace Y] :
    CompleteSpace (BoundedContinuousFunction X Y) := by
  first
  | exact _root_.completeSpace_boundedContinuousFunction
  | solve | apply _root_.completeSpace_boundedContinuousFunction <;> assumption

#print axioms recovered_18

theorem recovered_19
    {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (fseq : ℕ → X → Y) (f : X → Y)
    (hcont : ∀ n, Continuous (fseq n))
    (hconv : TendstoUniformly fseq f Filter.atTop) :
    Continuous f := by
  first
  | exact _root_.continuous_of_tendstoUniformly
  | solve | apply _root_.continuous_of_tendstoUniformly <;> assumption

#print axioms recovered_19
end Section04
end Chap03



end Recovery_F_9b86ac329d7baa0c24b0c4d6
