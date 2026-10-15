import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section02
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ff49b3d0d3d9aece8dfe33d8



section Chap07
section Section02

section

variable {X : Type*} [PseudoMetricSpace X] (x : X) (δ : ℝ)

/-  Definition 7.2.1. In a metric space `(X, d)`, the open ball (ball) of radius
`δ > 0` around `x` is `B(x, δ) = { y ∈ X | d(x, y) < δ }`, and the closed ball is
`C(x, δ) = { y ∈ X | d(x, y) ≤ δ }`. -/

def recovered_0 : Set X := {y : X | dist y x < δ}

/-  Closed ball with center `x` and radius `δ`. -/

example : @recovered_0 = @_root_.openBall := rfl
#print axioms recovered_0

def recovered_1 : Set X := {y : X | dist y x ≤ δ}

/-  The book's open ball agrees with `Metric.ball`. -/

example : @recovered_1 = @_root_.closedBall := rfl
#print axioms recovered_1

theorem recovered_2 : openBall x δ = Metric.ball x δ := by
  first
  | exact _root_.openBall_eq_metric_ball
  | solve | apply _root_.openBall_eq_metric_ball <;> assumption

#print axioms recovered_2

theorem recovered_3 :
    closedBall x δ = Metric.closedBall x δ := by
  first
  | exact _root_.closedBall_eq_metric_closedBall
  | solve | apply _root_.closedBall_eq_metric_closedBall <;> assumption

#print axioms recovered_3
end

section

variable (x δ : ℝ)

/-  Example 7.2.2. In `ℝ` with its usual metric, the open ball `B(x, δ)` of
radius `δ > 0` around `x` is the open interval `(x - δ, x + δ)`, and the closed
ball `C(x, δ)` is the closed interval `[x - δ, x + δ]`. -/

lemma recovered_4 :
    openBall x δ = Set.Ioo (x - δ) (x + δ) := by
  first
  | exact _root_.real_openBall_eq_Ioo
  | solve | apply _root_.real_openBall_eq_Ioo <;> assumption

#print axioms recovered_4

lemma recovered_5 :
    closedBall x δ = Set.Icc (x - δ) (x + δ) := by
  first
  | exact _root_.real_closedBall_eq_Icc
  | solve | apply _root_.real_closedBall_eq_Icc <;> assumption

#print axioms recovered_5
end


lemma recovered_6
    (y : { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }) :
    y ∈ Metric.ball
        (x :=
            (⟨0, by
              constructor <;> norm_num⟩ :
            { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }))
        (1 / 2 : ℝ) ↔
      (y : ℝ) < (1 / 2 : ℝ) := by
  first
  | exact _root_.mem_unitInterval_ball_half_iff
  | solve | apply _root_.mem_unitInterval_ball_half_iff <;> assumption

#print axioms recovered_6

lemma recovered_7 :
    Metric.ball
        (x :=
          (⟨0, by
            constructor <;> norm_num⟩ :
            { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 }))
        (1 / 2 : ℝ) =
      { y : { y : ℝ // y ∈ Set.Icc (0 : ℝ) 1 } |
        (y : ℝ) < (1 / 2 : ℝ) } := by
  first
  | exact _root_.unitInterval_ball_half
  | solve | apply _root_.unitInterval_ball_half <;> assumption

#print axioms recovered_7

def recovered_8 {X : Type*} [PseudoMetricSpace X] (V : Set X) : Prop :=
  ∀ x ∈ V, ∃ δ > 0, Metric.ball x δ ⊆ V

/-  A set is closed in the metric sense if its complement is open. -/

example : @recovered_8 = @_root_.IsOpenMetric := rfl
#print axioms recovered_8

def recovered_9 {X : Type*} [PseudoMetricSpace X] (E : Set X) : Prop :=
  IsOpenMetric (Eᶜ)

/-  The book's notion of an open set agrees with the topological notion coming
from the metric space structure. -/

example : @recovered_9 = @_root_.IsClosedMetric := rfl
#print axioms recovered_9

theorem recovered_10 {X : Type*} [PseudoMetricSpace X] (V : Set X) :
    IsOpenMetric V ↔ IsOpen V := by
  first
  | exact _root_.isOpenMetric_iff_isOpen
  | solve | apply _root_.isOpenMetric_iff_isOpen <;> assumption

#print axioms recovered_10

theorem recovered_11 {X : Type*} [PseudoMetricSpace X]
    (E : Set X) :
    IsClosedMetric E ↔ IsClosed E := by
  first
  | exact _root_.isClosedMetric_iff_isClosed
  | solve | apply _root_.isClosedMetric_iff_isClosed <;> assumption

#print axioms recovered_11

theorem isOpenMetric.recovered_12 {X : Type*} [PseudoMetricSpace X] {V : Set X}
    {x : X} (hV : IsOpenMetric V) (hx : x ∈ V) : V ∈ nhds x := by
  first
  | exact _root_.isOpenMetric.mem_nhds
  | solve | apply _root_.isOpenMetric.mem_nhds <;> assumption

#print axioms isOpenMetric.recovered_12

lemma recovered_13 : IsOpen (Set.Ioi (0 : ℝ)) := by
  first
  | exact _root_.real_Ioi_zero_isOpen
  | solve | apply _root_.real_Ioi_zero_isOpen <;> assumption

#print axioms recovered_13

lemma recovered_14 : IsClosed (Set.Ici (0 : ℝ)) := by
  first
  | exact _root_.real_Ici_zero_isClosed
  | solve | apply _root_.real_Ici_zero_isClosed <;> assumption

#print axioms recovered_14

lemma recovered_15 : ¬ IsOpen (Set.Ico (0 : ℝ) 1) := by
  first
  | exact _root_.real_Ico_zero_one_not_isOpen
  | solve | apply _root_.real_Ico_zero_one_not_isOpen <;> assumption

#print axioms recovered_15

lemma recovered_16 : ¬ IsClosed (Set.Ico (0 : ℝ) 1) := by
  first
  | exact _root_.real_Ico_zero_one_not_isClosed
  | solve | apply _root_.real_Ico_zero_one_not_isClosed <;> assumption

#print axioms recovered_16

lemma recovered_17 {X : Type*} [PseudoMetricSpace X] [T1Space X] (x : X) :
    IsClosed ({x} : Set X) := by
  first
  | exact _root_.singleton_isClosed
  | solve | apply _root_.singleton_isClosed <;> assumption

#print axioms recovered_17

lemma recovered_18 : ¬ IsOpen ({0} : Set ℝ) := by
  first
  | exact _root_.real_singleton_zero_not_isOpen
  | solve | apply _root_.real_singleton_zero_not_isOpen <;> assumption

#print axioms recovered_18

lemma recovered_19 {X : Type*} [PseudoMetricSpace X]
    [Subsingleton X] (x : X) :
    IsOpen ({x} : Set X) := by
  first
  | exact _root_.singleton_isOpen_of_subsingleton
  | solve | apply _root_.singleton_isOpen_of_subsingleton <;> assumption

#print axioms recovered_19

lemma recovered_20 {X : Type*} [PseudoMetricSpace X] :
    (IsOpen (∅ : Set X) ∧ IsOpen (Set.univ : Set X)) ∧
      (∀ {ι : Type*} (s : Finset ι) (V : ι → Set X),
        (∀ i, IsOpen (V i)) → IsOpen (⋂ i ∈ s, V i)) ∧
      (∀ {ι : Sort*} (V : ι → Set X),
        (∀ i, IsOpen (V i)) → IsOpen (⋃ i, V i)) := by
  first
  | exact _root_.open_sets_basic
  | solve | apply _root_.open_sets_basic <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) ⊆
      ({0} : Set ℝ) := by
  first
  | exact _root_.iInter_openIntervals_subset_singleton
  | solve | apply _root_.iInter_openIntervals_subset_singleton <;> assumption

#print axioms recovered_21

lemma recovered_22 :
    (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) =
      ({0} : Set ℝ) := by
  first
  | exact _root_.iInter_openIntervals_eq_singleton
  | solve | apply _root_.iInter_openIntervals_eq_singleton <;> assumption

#print axioms recovered_22

lemma recovered_23 :
    ¬ IsOpen (⋂ n : ℕ, Set.Ioo (-(1 / (n.succ : ℝ))) (1 / (n.succ : ℝ))) := by
  first
  | exact _root_.not_isOpen_iInter_openIntervals
  | solve | apply _root_.not_isOpen_iInter_openIntervals <;> assumption

#print axioms recovered_23

lemma recovered_24 {X : Type*} [PseudoMetricSpace X] :
    (IsClosed (∅ : Set X) ∧ IsClosed (Set.univ : Set X)) ∧
      (∀ {ι : Sort*} (E : ι → Set X),
        (∀ i, IsClosed (E i)) → IsClosed (⋂ i, E i)) ∧
      (∀ {ι : Type*} (s : Finset ι) (E : ι → Set X),
        (∀ i, IsClosed (E i)) → IsClosed (⋃ i ∈ s, E i)) := by
  first
  | exact _root_.closed_sets_basic
  | solve | apply _root_.closed_sets_basic <;> assumption

#print axioms recovered_24

lemma recovered_25 {X : Type*} [PseudoMetricSpace X]
    (x : X) {δ : ℝ} (_hδ : 0 < δ) :
    IsOpen (openBall x δ) ∧ IsClosed (closedBall x δ) := by
  first
  | exact _root_.openBall_isOpen_closedBall_isClosed
  | solve | apply _root_.openBall_isOpen_closedBall_isClosed <;> assumption

#print axioms recovered_25

lemma recovered_26 {a b : ℝ} (_h : a < b) :
    IsOpen (Set.Ioo a b) ∧ IsOpen (Set.Ioi a) ∧ IsOpen (Set.Iio b) ∧
      IsClosed (Set.Icc a b) ∧ IsClosed (Set.Ici a) ∧ IsClosed (Set.Iic b) := by
  first
  | exact _root_.real_intervals_open_closed
  | solve | apply _root_.real_intervals_open_closed <;> assumption

#print axioms recovered_26

lemma recovered_27 {X : Type*} {Y : Set X} (U : Set Y)
    (V : Set X) :
    Subtype.val ⁻¹' V = U ↔ V ∩ Y = Subtype.val '' U := by
  first
  | exact _root_.preimage_eq_iff_inter_image_subtype
  | solve | apply _root_.preimage_eq_iff_inter_image_subtype <;> assumption

#print axioms recovered_27

lemma recovered_28 {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {U : Set Y} :
    IsOpen U → ∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U := by
  first
  | exact _root_.subspace_open_exists_open_superset
  | solve | apply _root_.subspace_open_exists_open_superset <;> assumption

#print axioms recovered_28

lemma recovered_29 {X : Type*} [PseudoMetricSpace X]
    {Y : Set X} {U : Set Y} :
    (∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U) → IsOpen U := by
  first
  | exact _root_.exists_open_superset_subspace_open
  | solve | apply _root_.exists_open_superset_subspace_open <;> assumption

#print axioms recovered_29

lemma recovered_30 {X : Type*} {V U : Set X} (hUV : U ⊆ V) :
    Subtype.val '' (Subtype.val ⁻¹' U : Set V) = U := by
  first
  | exact _root_.image_preimage_subtype_eq
  | solve | apply _root_.image_preimage_subtype_eq <;> assumption

#print axioms recovered_30

lemma recovered_31 {X : Type*} [PseudoMetricSpace X] {Y : Set X} (U : Set Y) :
    IsOpen U ↔ ∃ V : Set X, IsOpen V ∧ V ∩ Y = Subtype.val '' U := by
  first
  | exact _root_.subspace_open_iff
  | solve | apply _root_.subspace_open_iff <;> assumption

#print axioms recovered_31

lemma recovered_32 {X : Type*} [PseudoMetricSpace X] {V U : Set X}
    (hV : IsOpen V) (hUV : U ⊆ V) :
    IsOpen (Subtype.val ⁻¹' U : Set V) ↔ IsOpen U := by
  first
  | exact _root_.open_in_open_subspace_iff
  | solve | apply _root_.open_in_open_subspace_iff <;> assumption

#print axioms recovered_32

lemma recovered_33 {X : Type*} [PseudoMetricSpace X]
    {E F : Set X} (hE : IsClosed E) (hFE : F ⊆ E) :
    IsClosed (Subtype.val ⁻¹' F : Set E) ↔ IsClosed F := by
  first
  | exact _root_.closed_in_closed_subspace_iff
  | solve | apply _root_.closed_in_closed_subspace_iff <;> assumption

#print axioms recovered_33

def recovered_34 (X : Type*) [PseudoMetricSpace X] : Prop :=
  Nonempty X ∧
    ∀ V : Set X, IsOpen V → IsClosed V → V = (∅ : Set X) ∨ V = Set.univ

/-  The book's notion of a connected metric space agrees with
`ConnectedSpace`. -/

example : @recovered_34 = @_root_.IsConnectedMetricSpace := rfl
#print axioms recovered_34

theorem recovered_35 (X : Type*)
    [PseudoMetricSpace X] :
    IsConnectedMetricSpace X ↔ ConnectedSpace X := by
  first
  | exact _root_.isConnectedMetricSpace_iff_connectedSpace
  | solve | apply _root_.isConnectedMetricSpace_iff_connectedSpace <;> assumption

#print axioms recovered_35

def recovered_36 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Prop :=
  IsConnected A

/-  Proposition 7.2.14. A nonempty subset `S` of a metric space is disconnected
iff there are open sets `U₁` and `U₂` in the ambient space such that
`U₁ ∩ U₂ ∩ S = ∅`, both intersections `U₁ ∩ S` and `U₂ ∩ S` are nonempty, and
`S = (U₁ ∩ S) ∪ (U₂ ∩ S)`. -/

example : @recovered_36 = @_root_.IsConnectedSubset := rfl
#print axioms recovered_36

lemma recovered_37 {X : Type*} [PseudoMetricSpace X]
    {S : Set X} (hS : S.Nonempty) :
    ¬ IsConnectedSubset S ↔
      ∃ U₁ U₂ : Set X,
        IsOpen U₁ ∧ IsOpen U₂ ∧
          U₁ ∩ U₂ ∩ S = (∅ : Set X) ∧
          (U₁ ∩ S).Nonempty ∧ (U₂ ∩ S).Nonempty ∧
          S = (U₁ ∩ S) ∪ (U₂ ∩ S) := by
  first
  | exact _root_.disconnected_iff_exists_open_separation
  | solve | apply _root_.disconnected_iff_exists_open_separation <;> assumption

#print axioms recovered_37

lemma recovered_38 {S : Set ℝ} {z : ℝ} (hz : z ∉ S) :
    S ⊆ Set.Iio z ∪ Set.Ioi z := by
  first
  | exact _root_.subset_union_Iio_Ioi_of_not_mem
  | solve | apply _root_.subset_union_Iio_Ioi_of_not_mem <;> assumption

#print axioms recovered_38

lemma recovered_39 {S : Set ℝ} {x y z : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (hxz : x < z) (hzy : z < y) (hz : z ∉ S) :
    ¬ IsConnectedSubset (S : Set ℝ) := by
  exact _root_.real_set_disconnected_of_gap (x := x) (y := y) (z := z) hx hy hxz hzy hz

#print axioms recovered_39

lemma recovered_40 {S : Set ℝ} (hS : S.Nonempty) :
    IsConnected S ↔ Set.OrdConnected S ∨ ∃ x : ℝ, S = ({x} : Set ℝ) := by
  first
  | exact _root_.real_connected_iff_interval_or_singleton
  | solve | apply _root_.real_connected_iff_interval_or_singleton <;> assumption

#print axioms recovered_40
section


noncomputable local instance recovered_41 :
    PseudoMetricSpace Bool :=
  PseudoMetricSpace.induced (fun b : Bool => if b then (1 : ℝ) else 0) inferInstance


example : @recovered_41 = @_root_.discretePseudoMetricSpaceBool := rfl
#print axioms recovered_41

noncomputable local instance : UniformSpace Bool :=
  (inferInstance : PseudoMetricSpace Bool).toUniformSpace


noncomputable local instance : TopologicalSpace Bool :=
  (inferInstance : UniformSpace Bool).toTopologicalSpace

/-  Example 7.2.17. In a two point space with the discrete metric, the ball of
radius `2` around one point is the whole space, which splits into two disjoint
open singletons and is therefore not connected. -/

lemma recovered_44 :
    Metric.ball (x := true) (2 : ℝ) = (Set.univ : Set Bool) ∧
      ¬ IsConnected (Set.univ : Set Bool) := by
  first
  | exact _root_.discrete_two_point_ball_not_connected
  | solve | apply _root_.discrete_two_point_ball_not_connected <;> assumption

#print axioms recovered_44
end

/-  Definition 7.2.18. In a metric space `(X, d)` and for `A ⊆ X`, the closure
`Ā` is the intersection of all closed sets containing `A`. -/

def recovered_45 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  ⋂₀ {E : Set X | IsClosed E ∧ A ⊆ E}

/-  The closure defined as the intersection of closed supersets agrees with the
topological closure. -/

example : @recovered_45 = @_root_.closureByClosed := rfl
#print axioms recovered_45

theorem recovered_46 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : closureByClosed A = closure A := by
  first
  | exact _root_.closureByClosed_eq_closure
  | solve | apply _root_.closureByClosed_eq_closure <;> assumption

#print axioms recovered_46

lemma recovered_47 {X : Type*} [PseudoMetricSpace X] (A : Set X) :
    IsClosed (closure A) ∧ A ⊆ closure A ∧ (IsClosed A → closure A = A) := by
  first
  | exact _root_.closure_properties
  | solve | apply _root_.closure_properties <;> assumption

#print axioms recovered_47

lemma recovered_48 :
    closure (Set.Ioo (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.closure_openInterval_zero_one
  | solve | apply _root_.closure_openInterval_zero_one <;> assumption

#print axioms recovered_48

lemma recovered_49 :
    Subtype.val '' {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} = Set.Ioo (0 : ℝ) 1 := by
  first
  | exact _root_.image_subtype_lt_one_eq_Ioo
  | solve | apply _root_.image_subtype_lt_one_eq_Ioo <;> assumption

#print axioms recovered_49

lemma recovered_50 (x : Set.Ioi (0 : ℝ)) :
    x ∈ closure ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}) ↔
      (x : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
  first
  | exact _root_.closure_subtype_rewrite
  | solve | apply _root_.closure_subtype_rewrite <;> assumption

#print axioms recovered_50

lemma recovered_51 (x : Set.Ioi (0 : ℝ)) :
    (x : ℝ) ∈ Set.Icc (0 : ℝ) 1 ↔ (x : ℝ) ≤ 1 := by
  first
  | exact _root_.mem_target_set_iff_le_one
  | solve | apply _root_.mem_target_set_iff_le_one <;> assumption

#print axioms recovered_51

lemma recovered_52 :
    closure ({x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}) =
      {x : Set.Ioi (0 : ℝ) | (x : ℝ) ≤ 1} := by
  first
  | exact _root_.closure_Ioo_in_Ioi_eq_Ioc
  | solve | apply _root_.closure_Ioo_in_Ioi_eq_Ioc <;> assumption

#print axioms recovered_52

lemma recovered_53 {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ closure A ↔
      ∀ δ > 0, (Metric.ball x δ ∩ A).Nonempty := by
  first
  | exact _root_.mem_closure_iff_ball_intersects
  | solve | apply _root_.mem_closure_iff_ball_intersects <;> assumption

#print axioms recovered_53

def recovered_54 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  {x | x ∈ A ∧ ∃ δ > 0, Metric.ball x δ ⊆ A}

/-  The metric description of the interior agrees with the topological interior
coming from the metric space structure. -/

example : @recovered_54 = @_root_.metricInterior := rfl
#print axioms recovered_54

theorem recovered_55 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : metricInterior A = interior A := by
  first
  | exact _root_.metricInterior_eq_interior
  | solve | apply _root_.metricInterior_eq_interior <;> assumption

#print axioms recovered_55

def recovered_56 {X : Type*} [PseudoMetricSpace X] (A : Set X) : Set X :=
  closure A \ metricInterior A

/-  The boundary defined via closure and interior agrees with the topological
frontier. -/

example : @recovered_56 = @_root_.metricBoundary := rfl
#print axioms recovered_56

theorem recovered_57 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : metricBoundary A = frontier A := by
  first
  | exact _root_.metricBoundary_eq_frontier
  | solve | apply _root_.metricBoundary_eq_frontier <;> assumption

#print axioms recovered_57

lemma recovered_58 :
    closure (Set.Ioc (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 ∧
      interior (Set.Ioc (0 : ℝ) 1) = Set.Ioo (0 : ℝ) 1 ∧
      frontier (Set.Ioc (0 : ℝ) 1) = ({0, 1} : Set ℝ) := by
  first
  | exact _root_.closure_interior_boundary_Ioc_zero_one
  | solve | apply _root_.closure_interior_boundary_Ioc_zero_one <;> assumption

#print axioms recovered_58

lemma recovered_59 :
    closure ({true} : Set Bool) = ({true} : Set Bool) ∧
      interior ({true} : Set Bool) = ({true} : Set Bool) ∧
      frontier ({true} : Set Bool) = (∅ : Set Bool) := by
  first
  | exact _root_.closure_interior_boundary_discrete_pair
  | solve | apply _root_.closure_interior_boundary_discrete_pair <;> assumption

#print axioms recovered_59

lemma recovered_60 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : IsOpen (interior A) ∧ IsClosed (frontier A) := by
  first
  | exact _root_.interior_open_boundary_closed
  | solve | apply _root_.interior_open_boundary_closed <;> assumption

#print axioms recovered_60

lemma recovered_61 {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∉ interior A ↔ ∀ δ > 0, (Metric.ball x δ ∩ Aᶜ).Nonempty := by
  first
  | exact _root_.not_mem_interior_iff_ball_meets_compl
  | solve | apply _root_.not_mem_interior_iff_ball_meets_compl <;> assumption

#print axioms recovered_61

lemma recovered_62 {X : Type*}
    [PseudoMetricSpace X] (A : Set X) :
    IsOpen (metricInterior A) ∧ IsClosed (metricBoundary A) := by
  first
  | exact _root_.metricInterior_open_metricBoundary_closed
  | solve | apply _root_.metricInterior_open_metricBoundary_closed <;> assumption

#print axioms recovered_62

lemma recovered_63 {X : Type*} [PseudoMetricSpace X]
    {A : Set X} {x : X} :
    x ∈ frontier A ↔
      ∀ δ > 0,
        (Metric.ball x δ ∩ A).Nonempty ∧ (Metric.ball x δ ∩ Aᶜ).Nonempty := by
  first
  | exact _root_.mem_frontier_iff_ball_intersects
  | solve | apply _root_.mem_frontier_iff_ball_intersects <;> assumption

#print axioms recovered_63

lemma recovered_64 {X : Type*} [PseudoMetricSpace X]
    (A : Set X) : frontier A = closure A ∩ closure (Aᶜ) := by
  first
  | exact _root_.frontier_eq_closure_inter_closure_compl
  | solve | apply _root_.frontier_eq_closure_inter_closure_compl <;> assumption

#print axioms recovered_64
end Section02
end Chap07



end Recovery_F_ff49b3d0d3d9aece8dfe33d8
