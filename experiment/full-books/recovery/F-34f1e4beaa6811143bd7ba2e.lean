import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section03
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_34f1e4beaa6811143bd7ba2e



section Chap01
section Section03

variable {X : Type*} [MetricSpace X]

/-  Definition 1.15 (Relative topology). Let `(X,d)` be a metric space and let `Y`
be a subset of `X`. The induced metric subspace on `Y` is the metric space `(Y, d`
restricted to `Y x Y`). A subset `E` of `Y` is relatively open in `Y` if for every
`y` in `E` there exists `r > 0` such that `{z in Y | dist y z < r}` is contained in
`E`. A subset `E` of `Y` is relatively closed in `Y` if it is closed in the induced
metric space, equivalently if `Y \ E` is relatively open in `Y`. Used in Proposition 1.18. -/

abbrev recovered_0 (Y : Set X) := {x : X // Y x}

/-  A subset `E` of `Y` is relatively open in `Y` if it is open in the metric
subspace induced on `Y`. Used in Proposition 1.18. -/

example : @recovered_0 = @_root_.inducedMetricSubspace := rfl
#print axioms recovered_0

def recovered_1 (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsOpen (Set.preimage (Subtype.val : {x // Y x} -> X) E))

/-  A subset `E` of `Y` is relatively closed in `Y` if it is closed in the metric
subspace induced on `Y`. Used in Proposition 1.18. -/

example : @recovered_1 = @_root_.IsRelOpen := rfl
#print axioms recovered_1

def recovered_2 (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsClosed (Set.preimage (Subtype.val : {x // Y x} -> X) E))


example : @recovered_2 = @_root_.IsRelClosed := rfl
#print axioms recovered_2
omit [MetricSpace X] in
/-  Helper for Proposition 1.18: preimage of an intersection with `Y` under the
subtype inclusion equals the preimage of the first set. -/

lemma recovered_3 {Y V : Set X} :
    Set.preimage (Subtype.val : {x // Y x} → X) (Set.inter V Y) =
      Set.preimage (Subtype.val : {x // Y x} → X) V := by
  exact Subtype.preimage_coe_inter_self (s := Y) (t := V)

#print axioms recovered_3
omit [MetricSpace X] in
/-  Helper for Proposition 1.18: recover `E = V ∩ Y` from equality of preimages. -/

lemma recovered_4 {Y E V : Set X}
    (hEY : E ⊆ Y)
    (hpre :
      Set.preimage (Subtype.val : {x // Y x} → X) V =
        Set.preimage (Subtype.val : {x // Y x} → X) E) :
    E = Set.inter V Y := by
  first
  | exact _root_.helperForProposition_1_18_eq_inter_of_preimage_eq
  | solve | apply _root_.helperForProposition_1_18_eq_inter_of_preimage_eq <;> assumption

#print axioms recovered_4

theorem recovered_5 {Y E : Set X} :
    (IsRelOpen Y E ↔ ∃ V : Set X, IsOpen V ∧ E = Set.inter V Y) ∧
      (IsRelClosed Y E ↔ ∃ K : Set X, IsClosed K ∧ E = Set.inter K Y) := by
  first
  | exact _root_.relOpen_relClosed_iff_eq_inter
  | solve | apply _root_.relOpen_relClosed_iff_eq_inter <;> assumption

#print axioms recovered_5

lemma recovered_6 {Y E : Set X} :
    IsRelOpen Y E ↔ ∃ V : Set X, IsOpen V ∧ E = Set.inter V Y := by
  first
  | exact _root_.isRelOpen_iff_eq_inter
  | solve | apply _root_.isRelOpen_iff_eq_inter <;> assumption

#print axioms recovered_6

lemma recovered_7 {Y E : Set X} :
    IsRelClosed Y E ↔ ∃ K : Set X, IsClosed K ∧ E = Set.inter K Y := by
  first
  | exact _root_.isRelClosed_iff_eq_inter
  | solve | apply _root_.isRelClosed_iff_eq_inter <;> assumption

#print axioms recovered_7
end Section03
end Chap01



end Recovery_F_34f1e4beaa6811143bd7ba2e
