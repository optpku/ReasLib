import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section04
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f5359ce2ba94c5319050e077




section Chap02
section Section04

/-  A metric space is disconnected if it admits disjoint nonempty open subsets whose union is the
whole space. -/

def recovered_0 (X : Type*) [MetricSpace X] : Prop :=
  ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
    V ∪ W = Set.univ

/-  Definition 2.7: [Connected and disconnected metric spaces] Let `(X, d)` be a metric space. We
say that `X` is disconnected iff there exist disjoint non-empty open sets `V` and `W` in `X` such
that `V ∪ W = X` (equivalently, `X` contains a non-empty proper subset that is both closed and
open). We say that `X` is connected iff it is non-empty and not disconnected; the empty set is
declared neither connected nor disconnected. -/

example : @recovered_0 = @_root_.IsDisconnectedMetricSpace := rfl
#print axioms recovered_0

def recovered_1 (X : Type*) [MetricSpace X] : Prop :=
  Nonempty X ∧ ¬ IsDisconnectedMetricSpace X

/-  Definition 2.8: [Connected sets] Let `(X, d)` be a metric space and let `Y ⊆ X`. Equip `Y`
with the subspace metric. The subset `Y` is called connected if `(Y, d_Y)` is connected; it is
called disconnected if `(Y, d_Y)` is disconnected. -/

example : @recovered_1 = @_root_.TaoIsConnectedMetricSpace := rfl
#print axioms recovered_1

def recovered_2 (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  TaoIsConnectedMetricSpace (Subtype Y)

/-  A subset is disconnected when its subtype with the subspace metric is a disconnected metric
space. -/

example : @recovered_2 = @_root_.TaoIsConnectedSubset := rfl
#print axioms recovered_2

def recovered_3 (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  IsDisconnectedMetricSpace (Subtype Y)

/-  Helper for Theorem 2.8: characterize disconnectedness via preconnectedness of the universe. -/

example : @recovered_3 = @_root_.IsDisconnectedSubset := rfl
#print axioms recovered_3

lemma recovered_4
    (Y : Type*) [MetricSpace Y] :
    IsDisconnectedMetricSpace Y ↔ ¬ IsPreconnected (Set.univ : Set Y) := by
  first
  | exact _root_.isDisconnectedMetricSpace_iff_not_isPreconnected_univ
  | solve | apply _root_.isDisconnectedMetricSpace_iff_not_isPreconnected_univ <;> assumption

#print axioms recovered_4

lemma recovered_5
    (Y : Type*) [MetricSpace Y] :
    TaoIsConnectedMetricSpace Y ↔ IsConnected (Set.univ : Set Y) := by
  first
  | exact _root_.helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ
  | solve | apply _root_.helperForTheorem_2_8_isConnectedMetricSpace_iff_isConnected_univ <;> assumption

#print axioms recovered_5

lemma recovered_6 (X : Set Real) :
    TaoIsConnectedSubset Real X ↔ IsConnected X := by
  first
  | exact _root_.helperForTheorem_2_8_isConnectedSubset_real_iff_isConnected
  | solve | apply _root_.helperForTheorem_2_8_isConnectedSubset_real_iff_isConnected <;> assumption

#print axioms recovered_6

lemma recovered_7
    {X : Set Real} (hX : X.Nonempty) : IsConnected X ↔ Set.OrdConnected X := by
  first
  | exact _root_.helperForTheorem_2_8_isConnected_iff_ordConnected_of_nonempty
  | solve | apply _root_.helperForTheorem_2_8_isConnected_iff_ordConnected_of_nonempty <;> assumption

#print axioms recovered_7

lemma recovered_8 (X : Set Real) :
    ( (∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X) ↔
        Set.OrdConnected X ) := by
  first
  | exact _root_.helperForTheorem_2_8_intervalProperty_lt_iff_ordConnected
  | solve | apply _root_.helperForTheorem_2_8_intervalProperty_lt_iff_ordConnected <;> assumption

#print axioms recovered_8

theorem recovered_9 (X : Set Real) (hX : X.Nonempty) :
    List.TFAE
      [TaoIsConnectedSubset Real X,
        ∀ ⦃x y : Real⦄, x ∈ X → y ∈ X → x < y → Set.Icc x y ⊆ X,
        Set.OrdConnected X] := by
  first
  | exact _root_.connected_subset_real_tfae
  | solve | apply _root_.connected_subset_real_tfae <;> assumption

#print axioms recovered_9

def recovered_10 (X : Type*) [MetricSpace X] (E : Set X) : Prop :=
  IsPathConnected E

/-  Helper for Theorem 2.9: `TaoIsConnectedSubset` is equivalent to `IsConnected`. -/

example : @recovered_10 = @_root_.IsPathConnectedSubset := rfl
#print axioms recovered_10

lemma recovered_11 (X : Type*) [MetricSpace X]
    (E : Set X) : TaoIsConnectedSubset X E ↔ IsConnected E := by
  first
  | exact _root_.helperForTheorem_2_9_isConnectedSubset_iff_isConnected
  | solve | apply _root_.helperForTheorem_2_9_isConnectedSubset_iff_isConnected <;> assumption

#print axioms recovered_11

lemma recovered_12 {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {f : X → Y} (hf : Continuous f) {E : Set X} (hE : IsConnected E) :
    IsConnected (f '' E) := by
  first
  | exact _root_.helperForTheorem_2_9_isConnected_image_of_continuous
  | solve | apply _root_.helperForTheorem_2_9_isConnected_image_of_continuous <;> assumption

#print axioms recovered_12

theorem recovered_13 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {E : Set X} (hE : TaoIsConnectedSubset X E) :
    TaoIsConnectedSubset Y (f '' E) := by
  first
  | exact _root_.continuous_image_connected_subset
  | solve | apply _root_.continuous_image_connected_subset <;> assumption

#print axioms recovered_13

theorem recovered_14 {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Continuous f) {E : Set X} (hE : TaoIsConnectedSubset X E) {a b : X} (ha : a ∈ E)
    (hb : b ∈ E) {y : ℝ} (hy : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a) :
    ∃ c ∈ E, f c = y := by
  exact _root_.intermediate_value_connected_subset (f := f) (a := a) (b := b) (y := y) hf hE ha hb hy

#print axioms recovered_14

lemma recovered_15 {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    {x y : Subtype E} (hxy : dist x y < (1 / 2 : ℝ)) : x = y := by
  first
  | exact _root_.helperForTheorem_2_11_subtype_eq_of_dist_lt_one_half
  | solve | apply _root_.helperForTheorem_2_11_subtype_eq_of_dist_lt_one_half <;> assumption

#print axioms recovered_15

lemma recovered_16 {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (x : Subtype E) : IsOpen ({x} : Set (Subtype E)) := by
  first
  | exact _root_.helperForTheorem_2_11_isOpen_singleton_subtype
  | solve | apply _root_.helperForTheorem_2_11_isOpen_singleton_subtype <;> assumption

#print axioms recovered_16

theorem recovered_17 {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (hE : ∃ x ∈ E, ∃ y ∈ E, x ≠ y) :
    IsDisconnectedSubset X E := by
  first
  | exact _root_.discreteMetric_disconnectedSubset_of_two_points
  | solve | apply _root_.discreteMetric_disconnectedSubset_of_two_points <;> assumption

#print axioms recovered_17

theorem recovered_18 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : TaoIsConnectedMetricSpace X)
    (hdisc : ∀ y1 y2 : Y, dist y1 y2 = discreteMetric (X := Y) y1 y2) (f : X → Y) :
    Continuous f ↔ ∀ x1 x2 : X, f x1 = f x2 := by
  first
  | exact _root_.continuous_iff_constant_of_connected_discrete
  | solve | apply _root_.continuous_iff_constant_of_connected_discrete <;> assumption

#print axioms recovered_18

theorem recovered_19 {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnectedSubset X E) :
    TaoIsConnectedSubset X E := by
  first
  | exact _root_.connected_subset_of_nonempty_path_connected
  | solve | apply _root_.connected_subset_of_nonempty_path_connected <;> assumption

#print axioms recovered_19

theorem recovered_20 {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnectedSubset X E) :
    TaoIsConnectedSubset X (closure E) := by
  first
  | exact _root_.connected_closure_of_path_connected_subset
  | solve | apply _root_.connected_closure_of_path_connected_subset <;> assumption

#print axioms recovered_20

theorem recovered_21 {X : Type*} [MetricSpace X] {E : Set X}
    (hE : TaoIsConnectedSubset X E) : TaoIsConnectedSubset X (closure E) := by
  first
  | exact _root_.connected_closure_of_connected_subset
  | solve | apply _root_.connected_closure_of_connected_subset <;> assumption

#print axioms recovered_21

def recovered_22 (X : Type*) [MetricSpace X] (x y : X) : Prop :=
  ∃ C : Set X, TaoIsConnectedSubset X C ∧ x ∈ C ∧ y ∈ C

/-  The equivalence class of a point under `ConnectedInSubset`. -/

example : @recovered_22 = @_root_.ConnectedInSubset := rfl
#print axioms recovered_22

def recovered_23 (X : Type*) [MetricSpace X] (x : X) : Set X :=
  {y : X | ConnectedInSubset X x y}

/-  Helper for Proposition 2.22: `ConnectedInSubset` matches membership in the connected component. -/

example : @recovered_23 = @_root_.ConnectedInSubsetClass := rfl
#print axioms recovered_23

lemma recovered_24
    {X : Type*} [MetricSpace X] {x y : X} :
    ConnectedInSubset X x y ↔ y ∈ connectedComponent x := by
  first
  | exact _root_.helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent
  | solve | apply _root_.helperForProposition_2_22_connectedInSubset_iff_mem_connectedComponent <;> assumption

#print axioms recovered_24

lemma recovered_25
    {X : Type*} [MetricSpace X] (x : X) :
    ConnectedInSubsetClass X x = connectedComponent x := by
  first
  | exact _root_.helperForProposition_2_22_class_eq_connectedComponent
  | solve | apply _root_.helperForProposition_2_22_class_eq_connectedComponent <;> assumption

#print axioms recovered_25

lemma recovered_26
    {X : Type*} [MetricSpace X] :
    Equivalence (ConnectedInSubset X) := by
  first
  | exact _root_.helperForProposition_2_22_equivalence_connectedInSubset
  | solve | apply _root_.helperForProposition_2_22_equivalence_connectedInSubset <;> assumption

#print axioms recovered_26

theorem recovered_27 (X : Type*) [MetricSpace X] :
    Equivalence (ConnectedInSubset X) ∧
      ∀ x : X, TaoIsConnectedSubset X (ConnectedInSubsetClass X x) ∧
        IsClosed (ConnectedInSubsetClass X x) := by
  first
  | exact _root_.connectedInSubset_equivalence_and_class_connected_closed
  | solve | apply _root_.connectedInSubset_equivalence_and_class_connected_closed <;> assumption

#print axioms recovered_27
end Section04
end Chap02



end Recovery_F_f5359ce2ba94c5319050e077
