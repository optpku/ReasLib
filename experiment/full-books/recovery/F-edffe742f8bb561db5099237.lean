import Lean
import Mathlib
import Analysis2_Tao_2022.Chap01.section04_part2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_edffe742f8bb561db5099237




section Chap01
section Section04

open Filter

/-  Helper for Theorem 1.4: the chosen subsequence converges to the diagonal class. -/

lemma recovered_0 (X : Type u) [MetricSpace X]
    {u : ℕ → CompletionViaFormalLimits X} {m : ℕ → ℕ}
    {x : ℕ → FormalLimit X}
    (hx : ∀ n, u (m n) = Quotient.mk (FormalLimitSetoid (X := X)) (x n))
    {k : ℕ → ℕ} (hkmono : Monotone k)
    (hA : ∀ n, ∀ j ≥ k n,
      dist ((x n).1 j) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hB : ∀ n, ∀ j ≥ k n,
      dist ((x (n + 1)).1 (k n)) ((x (n + 1)).1 j) < (1 / 2 : ℝ) ^ (n + 2))
    (hy : CauchySeq (fun n => (x n).1 (k n))) :
    Tendsto (fun n => u (m n)) atTop
      (nhds
        (Quotient.mk (FormalLimitSetoid (X := X))
          ⟨fun n => (x n).1 (k n), hy⟩)) := by
  first
  | exact _root_.helperForTheorem_1_4_subseq_tendsto
  | solve | apply _root_.helperForTheorem_1_4_subseq_tendsto <;> assumption

#print axioms recovered_0

theorem recovered_1 (X : Type u) [MetricSpace X] :
    CompleteSpace (CompletionViaFormalLimits X) := by
  first
  | exact _root_.completionViaFormalLimits_completeSpace
  | solve | apply _root_.completionViaFormalLimits_completeSpace <;> assumption

#print axioms recovered_1

lemma recovered_2 {X : Type u} [MetricSpace X] (x : X) :
    CauchySeq (fun _ : ℕ => x) := by
  first
  | exact _root_.cauchySeq_const'
  | solve | apply _root_.cauchySeq_const' <;> assumption

#print axioms recovered_2

def recovered_3 (X : Type u) [MetricSpace X] :
    X → CompletionViaFormalLimits X :=
  fun x =>
    Quotient.mk (FormalLimitSetoid (X := X))
      ⟨fun _ : ℕ => x, cauchySeq_const' (X := X) x⟩

/-  Proposition 1.25: Let `(X,d)` be a metric space, let `X̄` be the set of equivalence classes of
Cauchy sequences in `X`, and define `d_{X̄}(LIM x_n, LIM y_n) := lim_{n→∞} d(x_n,y_n)`. Define
`iota : X → X̄` by sending `x` to the equivalence class of the constant sequence. (i) For all
`x, y ∈ X`, one has `x = y` iff `iota x = iota y`. (ii) For all `x, y ∈ X`, one has
`d(x,y) = d_{X̄}(iota x, iota y)`. In particular, `iota` is an isometric embedding. -/

example : @recovered_3 = @_root_.completionViaFormalLimitsIota := rfl
#print axioms recovered_3

theorem recovered_4 (X : Type u) [MetricSpace X] :
    (∀ x y : X, x = y ↔ completionViaFormalLimitsIota X x = completionViaFormalLimitsIota X y) ∧
    (∀ x y : X,
      dist x y =
        completionViaFormalLimitsDist X (completionViaFormalLimitsIota X x)
          (completionViaFormalLimitsIota X y)) ∧
    Isometry (completionViaFormalLimitsIota X) := by
  first
  | exact _root_.completionViaFormalLimitsIota_props
  | solve | apply _root_.completionViaFormalLimitsIota_props <;> assumption

#print axioms recovered_4

lemma recovered_5 {X : Type u} [MetricSpace X] (x y : X) :
    x = y ↔ completionViaFormalLimitsIota X x = completionViaFormalLimitsIota X y := by
  first
  | exact _root_.completionViaFormalLimitsIota_eq_iff
  | solve | apply _root_.completionViaFormalLimitsIota_eq_iff <;> assumption

#print axioms recovered_5

lemma recovered_6 {X : Type u} [MetricSpace X] (x y : X) :
    dist x y =
      completionViaFormalLimitsDist X (completionViaFormalLimitsIota X x)
        (completionViaFormalLimitsIota X y) := by
  first
  | exact _root_.completionViaFormalLimitsIota_dist
  | solve | apply _root_.completionViaFormalLimitsIota_dist <;> assumption

#print axioms recovered_6

theorem recovered_7 {X : Type u} [MetricSpace X] :
    Isometry (completionViaFormalLimitsIota X) := by
  first
  | exact _root_.completionViaFormalLimitsIota_isometry
  | solve | apply _root_.completionViaFormalLimitsIota_isometry <;> assumption

#print axioms recovered_7

lemma recovered_8 {X : Type u} [MetricSpace X]
    (x : FormalLimit X) :
    Quotient.mk (FormalLimitSetoid (X := X)) x ∈
      closure (Set.range (completionViaFormalLimitsIota X)) := by
  first
  | exact _root_.helperForProposition_1_26_mk_mem_closure_range_iota
  | solve | apply _root_.helperForProposition_1_26_mk_mem_closure_range_iota <;> assumption

#print axioms recovered_8

theorem recovered_9 (X : Type u) [MetricSpace X] :
    DenseRange (completionViaFormalLimitsIota X) := by
  first
  | exact _root_.helperForProposition_1_26_denseRange_iota
  | solve | apply _root_.helperForProposition_1_26_denseRange_iota <;> assumption

#print axioms recovered_9

theorem recovered_10 (X : Type u) [MetricSpace X] :
    closure (Set.range (completionViaFormalLimitsIota X)) =
      (Set.univ : Set (CompletionViaFormalLimits X)) := by
  first
  | exact _root_.completionViaFormalLimits_closure_range
  | solve | apply _root_.completionViaFormalLimits_closure_range <;> assumption

#print axioms recovered_10

lemma recovered_11 {X : Type u} [MetricSpace X] (x : ℕ → X)
    {x0 : X} (hlim : Tendsto x atTop (nhds x0)) :
    Tendsto (fun n => dist (x n) x0) atTop (nhds 0) := by
  first
  | exact _root_.helperForProposition_1_27_tendsto_dist_to_limit
  | solve | apply _root_.helperForProposition_1_27_tendsto_dist_to_limit <;> assumption

#print axioms recovered_11

lemma recovered_12 {X : Type u} [MetricSpace X]
    (x : ℕ → X) {x0 : X} (hx : CauchySeq x) (hlim : Tendsto x atTop (nhds x0)) :
    FormalLimitRel (X := X) ⟨x, hx⟩
      ⟨fun _ : ℕ => x0, cauchySeq_const' (X := X) x0⟩ := by
  first
  | exact _root_.helperForProposition_1_27_formalLimitRel_const_of_tendsto
  | solve | apply _root_.helperForProposition_1_27_formalLimitRel_const_of_tendsto <;> assumption

#print axioms recovered_12

theorem recovered_13 {X : Type u} [MetricSpace X] (x : ℕ → X) {x0 : X}
    (hx : CauchySeq x) (hlim : Tendsto x atTop (nhds x0)) :
    Quotient.mk (FormalLimitSetoid (X := X)) ⟨x, hx⟩ = completionViaFormalLimitsIota X x0 := by
  first
  | exact _root_.completionViaFormalLimits_limit_eq_iota
  | solve | apply _root_.completionViaFormalLimits_limit_eq_iota <;> assumption

#print axioms recovered_13

theorem recovered_14 {X : Type*} [MetricSpace X] {Y : Set X} :
    CompleteSpace Y → IsClosed Y := by
  first
  | exact _root_.completeSpace_subtype_isClosed
  | solve | apply _root_.completeSpace_subtype_isClosed <;> assumption

#print axioms recovered_14

theorem recovered_15 {X : Type*} [MetricSpace X] {Y : Set X} :
    CompleteSpace X → IsClosed Y → CompleteSpace Y := by
  first
  | exact _root_.completeSpace_subtype_of_isClosed
  | solve | apply _root_.completeSpace_subtype_of_isClosed <;> assumption

#print axioms recovered_15

theorem recovered_16 (X : Type u) [MetricSpace X] :
    ∃ (Xbar : Type u) (inst : MetricSpace Xbar),
      (letI := inst;
        CompleteSpace Xbar ∧
          ∃ iota : X → Xbar, Isometry iota ∧ DenseRange iota) := by
  first
  | exact _root_.exists_completion_metricSpace
  | solve | apply _root_.exists_completion_metricSpace <;> assumption

#print axioms recovered_16
end Section04
end Chap01



end Recovery_F_edffe742f8bb561db5099237
