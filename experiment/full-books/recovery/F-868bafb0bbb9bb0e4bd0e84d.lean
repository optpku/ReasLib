import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section02
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_868bafb0bbb9bb0e4bd0e84d



section Chap02
section Section02

open Filter

/-  Definition 2.2: Pairing of functions. For functions `f : X → Y` and
`g : X → Z`, the pairing `(f,g)` is the function `X → Y × Z` given by
`x ↦ (f x, g x)`. -/

def recovered_0 {X Y Z : Type*} (f : X → Y) (g : X → Z) : X → Y × Z :=
  fun x => (f x, g x)

/-  Lemma 2.1: For functions `f, g : X → ℝ` and their direct sum
`(f, g) : X → ℝ × ℝ` with the Euclidean metric: (a) for any `x0`, `f` and `g`
are both continuous at `x0` iff `(f, g)` is continuous at `x0`; (b) `f` and
`g` are both continuous iff `(f, g)` is continuous. -/

example : @recovered_0 = @_root_.pairing := rfl
#print axioms recovered_0

lemma recovered_1 {X : Type*} [TopologicalSpace X]
    (f g : X → ℝ) :
    (∀ x0 : X, (ContinuousAt f x0 ∧ ContinuousAt g x0) ↔
        ContinuousAt (pairing f g) x0) ∧
      ((Continuous f ∧ Continuous g) ↔ Continuous (pairing f g)) := by
  first
  | exact _root_.continuousAt_and_continuous_pairing_iff
  | solve | apply _root_.continuousAt_and_continuous_pairing_iff <;> assumption

#print axioms recovered_1

lemma recovered_2 :
    Continuous (fun p : ℝ × ℝ => p.1 + p.2) ∧
      Continuous (fun p : ℝ × ℝ => p.1 - p.2) ∧
        Continuous (fun p : ℝ × ℝ => p.1 * p.2) ∧
          Continuous (fun p : ℝ × ℝ => max p.1 p.2) ∧
            Continuous (fun p : ℝ × ℝ => min p.1 p.2) ∧
              Continuous (fun p : ℝ × {y : ℝ // y ≠ 0} => p.1 / p.2) ∧
                (∀ c : ℝ, Continuous (fun x : ℝ => c * x)) := by
  first
  | exact _root_.continuous_real_operations_and_scalar_mul
  | solve | apply _root_.continuous_real_operations_and_scalar_mul <;> assumption

#print axioms recovered_2

lemma recovered_3 {X : Type*} [TopologicalSpace X]
    (c : ℝ) {f : X → ℝ} {x0 : X} (hf : ContinuousAt f x0) :
    ContinuousAt (fun x => c * f x) x0 := by
  first
  | exact _root_.helperForTheorem_2_4_continuousAt_const_mul
  | solve | apply _root_.helperForTheorem_2_4_continuousAt_const_mul <;> assumption

#print axioms recovered_3

lemma recovered_4 {X : Type*} [TopologicalSpace X]
    (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => c * f x) := by
  first
  | exact _root_.helperForTheorem_2_4_continuous_const_mul
  | solve | apply _root_.helperForTheorem_2_4_continuous_const_mul <;> assumption

#print axioms recovered_4

lemma recovered_5 {X : Type*}
    [TopologicalSpace X] {f g : X → ℝ} {x0 : X} (hf : ContinuousAt f x0)
    (hg : ContinuousAt g x0) (hgnz : ∀ x, g x ≠ 0) :
    ContinuousAt (fun x => f x / g x) x0 := by
  first
  | exact _root_.helperForTheorem_2_4_continuousAt_div_of_forall_ne_zero
  | solve | apply _root_.helperForTheorem_2_4_continuousAt_div_of_forall_ne_zero <;> assumption

#print axioms recovered_5

theorem recovered_6 {X : Type*} [MetricSpace X]
    (f g : X → ℝ) (c : ℝ) (x0 : X) :
    ((ContinuousAt f x0 ∧ ContinuousAt g x0) →
        (ContinuousAt (fun x => f x + g x) x0 ∧
          ContinuousAt (fun x => f x - g x) x0 ∧
            ContinuousAt (fun x => f x * g x) x0 ∧
              ContinuousAt (fun x => max (f x) (g x)) x0 ∧
                ContinuousAt (fun x => min (f x) (g x)) x0 ∧
                  ContinuousAt (fun x => c * f x) x0 ∧
                    ((∀ x : X, g x ≠ 0) →
                      ContinuousAt (fun x => f x / g x) x0))) ∧
      ((Continuous f ∧ Continuous g) →
        (Continuous (fun x => f x + g x) ∧
          Continuous (fun x => f x - g x) ∧
            Continuous (fun x => f x * g x) ∧
              Continuous (fun x => max (f x) (g x)) ∧
              Continuous (fun x => min (f x) (g x)) ∧
                Continuous (fun x => c * f x) ∧
                    ((∀ x : X, g x ≠ 0) →
                      Continuous (fun x => f x / g x)))) := by
  first
  | exact _root_.continuous_operations_at_and_continuous
  | solve | apply _root_.continuous_operations_at_and_continuous <;> assumption

#print axioms recovered_6

theorem recovered_7 {X : Type*} [MetricSpace X] (f : X → ℝ)
    (hf : Continuous f) : Continuous (fun x => |f x|) := by
  first
  | exact _root_.continuous_abs_comp
  | solve | apply _root_.continuous_abs_comp <;> assumption

#print axioms recovered_7

theorem recovered_8 :
    (Continuous (fun p : ℝ × ℝ => p.1) ∧
        Continuous (fun p : ℝ × ℝ => p.2)) ∧
      (∀ {X : Type*} [MetricSpace X] {f : ℝ → X}, Continuous f →
        (Continuous (fun p : ℝ × ℝ => f p.1) ∧
          Continuous (fun p : ℝ × ℝ => f p.2))) := by
  first
  | exact _root_.continuous_projections_and_coordinate_comp
  | solve | apply _root_.continuous_projections_and_coordinate_comp <;> assumption

#print axioms recovered_8

lemma recovered_9
    (c0 : ℝ) (i j : ℕ) :
    Continuous (fun p : ℝ × ℝ => c0 * (p.1 ^ i) * (p.2 ^ j)) := by
  first
  | exact _root_.helperForProposition_2_8_continuous_monomial
  | solve | apply _root_.helperForProposition_2_8_continuous_monomial <;> assumption

#print axioms recovered_9

lemma recovered_10
    (n m : ℕ) (c : ℕ → ℕ → ℝ) :
    Continuous (fun p : ℝ × ℝ =>
      Finset.sum (Finset.range (n + 1)) fun i =>
        Finset.sum (Finset.range (m + 1)) fun j =>
          c i j * (p.1 ^ i) * (p.2 ^ j)) := by
  first
  | exact _root_.helperForProposition_2_8_continuous_double_sum
  | solve | apply _root_.helperForProposition_2_8_continuous_double_sum <;> assumption

#print axioms recovered_10

lemma recovered_11
    {X : Type*} [MetricSpace X] {P : ℝ × ℝ → ℝ}
    (hP : Continuous P) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => P (f x, g x)) := by
  first
  | exact _root_.helperForProposition_2_8_continuous_comp
  | solve | apply _root_.helperForProposition_2_8_continuous_comp <;> assumption

#print axioms recovered_11

theorem recovered_12
    (n m : ℕ) (c : ℕ → ℕ → ℝ) :
    let P : ℝ × ℝ → ℝ :=
        fun p =>
          Finset.sum (Finset.range (n + 1)) fun i =>
            Finset.sum (Finset.range (m + 1)) fun j =>
              c i j * (p.1 ^ i) * (p.2 ^ j)
    ;
    Continuous P ∧
      (∀ {X : Type*} [MetricSpace X] {f g : X → ℝ},
        Continuous f → Continuous g → Continuous (fun x => P (f x, g x))) := by
  first
  | exact _root_.continuous_polynomial_two_variables
  | solve | apply _root_.continuous_polynomial_two_variables <;> assumption

#print axioms recovered_12

lemma recovered_13 {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : X → Z) (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairing f g) := by
  first
  | exact _root_.helperForProposition_2_9_continuous_pairing
  | solve | apply _root_.helperForProposition_2_9_continuous_pairing <;> assumption

#print axioms recovered_13

theorem recovered_14 {X : Type*} [TopologicalSpace X] {m n : ℕ}
    (f : X → EuclideanSpace ℝ (Fin m)) (g : X → EuclideanSpace ℝ (Fin n))
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (pairing f g) := by
  first
  | exact _root_.continuous_pairing_euclidean
  | solve | apply _root_.continuous_pairing_euclidean <;> assumption

#print axioms recovered_14

lemma recovered_15 (k : ℕ) (multi : Fin k → ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
      Finset.prod Finset.univ (fun j => x j ^ (multi j))) := by
  first
  | exact _root_.helperForProposition_2_10_continuous_monomial
  | solve | apply _root_.helperForProposition_2_10_continuous_monomial <;> assumption

#print axioms recovered_15

lemma recovered_16 (k : ℕ)
    (I : Finset (Fin k → ℕ)) (c : {i // i ∈ I} → ℝ) (i : {i // i ∈ I}) :
    Continuous (fun x : EuclideanSpace ℝ (Fin k) =>
      c i * Finset.prod Finset.univ (fun j => x j ^ (i.1 j))) := by
  first
  | exact _root_.helperForProposition_2_10_continuous_weighted_monomial
  | solve | apply _root_.helperForProposition_2_10_continuous_weighted_monomial <;> assumption

#print axioms recovered_16

theorem recovered_17 (k : ℕ) (hk : 1 ≤ k)
    (I : Finset (Fin k → ℕ)) (c : {i // i ∈ I} → ℝ) :
    let P : EuclideanSpace ℝ (Fin k) → ℝ :=
        fun x =>
          Finset.sum I.attach (fun i =>
            c i * Finset.prod Finset.univ (fun j => x j ^ (i.1 j)))
    ;
    Continuous P := by
  first
  | exact _root_.continuous_polynomial_multi_index
  | solve | apply _root_.continuous_polynomial_multi_index <;> assumption

#print axioms recovered_17

def recovered_18 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    (X × Y) → (X × Y) → ℝ :=
  fun p q => dist p.1 q.1 + dist p.2 q.2

/-  Helper for Proposition 2.11: sum distance vanishes on identical points. -/

example : @recovered_18 = @_root_.prodSumDist := rfl
#print axioms recovered_18

lemma recovered_19 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p : X × Y, prodSumDist (X:=X) (Y:=Y) p p = 0 := by
  first
  | exact _root_.helperForProposition_2_11_prodSumDist_self
  | solve | apply _root_.helperForProposition_2_11_prodSumDist_self <;> assumption

#print axioms recovered_19

lemma recovered_20 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p q : X × Y,
      prodSumDist (X:=X) (Y:=Y) p q = prodSumDist (X:=X) (Y:=Y) q p := by
  first
  | exact _root_.helperForProposition_2_11_prodSumDist_comm
  | solve | apply _root_.helperForProposition_2_11_prodSumDist_comm <;> assumption

#print axioms recovered_20

lemma recovered_21 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ p q r : X × Y,
      prodSumDist (X:=X) (Y:=Y) p r ≤
        prodSumDist (X:=X) (Y:=Y) p q + prodSumDist (X:=X) (Y:=Y) q r := by
  first
  | exact _root_.helperForProposition_2_11_prodSumDist_triangle
  | solve | apply _root_.helperForProposition_2_11_prodSumDist_triangle <;> assumption

#print axioms recovered_21

lemma recovered_22 (X Y : Type*)
    [MetricSpace X] [MetricSpace Y] :
    ∀ {p q : X × Y},
      prodSumDist (X:=X) (Y:=Y) p q = 0 → p = q := by
  first
  | exact _root_.helperForProposition_2_11_eq_of_prodSumDist_eq_zero
  | solve | apply _root_.helperForProposition_2_11_eq_of_prodSumDist_eq_zero <;> assumption

#print axioms recovered_22

theorem recovered_23 (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    ∃ m : MetricSpace (X × Y), m.dist = prodSumDist (X:=X) (Y:=Y) := by
  first
  | exact _root_.metricSpace_prod_sum_dist
  | solve | apply _root_.metricSpace_prod_sum_dist <;> assumption

#print axioms recovered_23

lemma recovered_24
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ x in nhds x0, ∀ᶠ y in nhds y0,
        f (x, y) ∈ Set.Ioo (f (x0, y0) - ε) (f (x0, y0) + ε) := by
  first
  | exact _root_.helperForProposition_2_12_eventually_Ioo_of_continuousAt
  | solve | apply _root_.helperForProposition_2_12_eventually_Ioo_of_continuousAt <;> assumption

#print axioms recovered_24

lemma recovered_25
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))) := by
  first
  | exact _root_.helperForProposition_2_12_tendsto_outer_limsup_inner_nhds
  | solve | apply _root_.helperForProposition_2_12_tendsto_outer_limsup_inner_nhds <;> assumption

#print axioms recovered_25

lemma recovered_26
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))) := by
  first
  | exact _root_.helperForProposition_2_12_tendsto_outer_liminf_inner_nhds
  | solve | apply _root_.helperForProposition_2_12_tendsto_outer_liminf_inner_nhds <;> assumption

#print axioms recovered_26

lemma recovered_27
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {x0 : X} {g : X → Y} {a : Y} (h : Filter.Tendsto g (nhds x0) (nhds a)) :
    g x0 = a := by
  first
  | exact _root_.helperForProposition_2_12_tendsto_nhds_forces_value_at_point
  | solve | apply _root_.helperForProposition_2_12_tendsto_nhds_forces_value_at_point <;> assumption

#print axioms recovered_27

lemma recovered_28
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    limUnder (nhds y0) (fun y => f (x0, y)) = f (x0, y0) ∧
      limUnder (nhds x0) (fun x => f (x, y0)) = f (x0, y0) := by
  first
  | exact _root_.helperForProposition_2_12_limUnder_section_at_point_eq
  | solve | apply _root_.helperForProposition_2_12_limUnder_section_at_point_eq <;> assumption

#print axioms recovered_28

theorem recovered_29
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    (Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.limsup (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.liminf (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (∀ {L1 L2 : ℝ},
        Filter.Tendsto (fun x => limUnder (nhds y0) (fun y => f (x, y))) (nhds x0) (nhds L1) →
        Filter.Tendsto (fun y => limUnder (nhds x0) (fun x => f (x, y))) (nhds y0) (nhds L2) →
        L1 = L2) := by
  first
  | exact _root_.iterated_limsup_liminf_eq_of_continuousAt
  | solve | apply _root_.iterated_limsup_liminf_eq_of_continuousAt <;> assumption

#print axioms recovered_29

theorem recovered_30 (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) :
    (∀ x : ℝ, Continuous (fun y : ℝ => f (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => f (x, y))) := by
  first
  | exact _root_.continuous_in_each_variable_of_continuous
  | solve | apply _root_.continuous_in_each_variable_of_continuous <;> assumption

#print axioms recovered_30

noncomputable def recovered_31 : ℝ × ℝ → ℝ :=
  fun p =>
    if p = (0, 0) then 0 else (p.1 * p.2) / (p.1 ^ 2 + p.2 ^ 2)

/-  Helper for Proposition 2.14: nonvanishing of `x^2 + y^2` when `x ≠ 0`. -/

example : @recovered_31 = @_root_.separateContinuityExample := rfl
#print axioms recovered_31

lemma recovered_32 {x : ℝ} (hx : x ≠ 0) :
    ∀ y : ℝ, x ^ 2 + y ^ 2 ≠ 0 := by
  first
  | exact _root_.helperForProposition_2_14_denominator_ne_zero_of_left_ne_zero
  | solve | apply _root_.helperForProposition_2_14_denominator_ne_zero_of_left_ne_zero <;> assumption

#print axioms recovered_32

lemma recovered_33 {y : ℝ} (hy : y ≠ 0) :
    ∀ x : ℝ, x ^ 2 + y ^ 2 ≠ 0 := by
  first
  | exact _root_.helperForProposition_2_14_denominator_ne_zero_of_right_ne_zero
  | solve | apply _root_.helperForProposition_2_14_denominator_ne_zero_of_right_ne_zero <;> assumption

#print axioms recovered_33

lemma recovered_34 {x : ℝ} (hx : x ≠ 0) :
    Continuous (fun y : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  first
  | exact _root_.helperForProposition_2_14_continuous_rational_fix_left
  | solve | apply _root_.helperForProposition_2_14_continuous_rational_fix_left <;> assumption

#print axioms recovered_34

lemma recovered_35 {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  first
  | exact _root_.helperForProposition_2_14_continuous_rational_fix_right
  | solve | apply _root_.helperForProposition_2_14_continuous_rational_fix_right <;> assumption

#print axioms recovered_35

lemma recovered_36 {x : ℝ} (hx : x ≠ 0) :
    (fun y : ℝ => separateContinuityExample (x, y)) =
      (fun y : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  first
  | exact _root_.helperForProposition_2_14_simp_section_of_left_ne_zero
  | solve | apply _root_.helperForProposition_2_14_simp_section_of_left_ne_zero <;> assumption

#print axioms recovered_36

lemma recovered_37 {y : ℝ} (hy : y ≠ 0) :
    (fun x : ℝ => separateContinuityExample (x, y)) =
      (fun x : ℝ => (x * y) / (x ^ 2 + y ^ 2)) := by
  first
  | exact _root_.helperForProposition_2_14_simp_section_of_right_ne_zero
  | solve | apply _root_.helperForProposition_2_14_simp_section_of_right_ne_zero <;> assumption

#print axioms recovered_37

lemma recovered_38 :
    (fun y : ℝ => separateContinuityExample (0, y)) = (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_2_14_section_left_zero
  | solve | apply _root_.helperForProposition_2_14_section_left_zero <;> assumption

#print axioms recovered_38

lemma recovered_39 :
    (fun x : ℝ => separateContinuityExample (x, 0)) = (fun _ => (0 : ℝ)) := by
  first
  | exact _root_.helperForProposition_2_14_section_right_zero
  | solve | apply _root_.helperForProposition_2_14_section_right_zero <;> assumption

#print axioms recovered_39

theorem recovered_40 :
    (∀ x : ℝ, Continuous (fun y : ℝ => separateContinuityExample (x, y))) ∧
      (∀ y : ℝ, Continuous (fun x : ℝ => separateContinuityExample (x, y))) := by
  first
  | exact _root_.continuous_in_each_variable_separateContinuityExample
  | solve | apply _root_.continuous_in_each_variable_separateContinuityExample <;> assumption

#print axioms recovered_40
end Section02
end Chap02



end Recovery_F_868bafb0bbb9bb0e4bd0e84d
