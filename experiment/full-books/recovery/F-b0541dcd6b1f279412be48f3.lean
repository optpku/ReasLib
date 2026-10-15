import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section01
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b0541dcd6b1f279412be48f3



open scoped BigOperators RealInnerProductSpace

universe u

section Chap07
section Section01

/-  Definition 7.1.1: A metric on a set `X` is a function
`d : X × X → ℝ` satisfying (i) `d x y ≥ 0` (nonnegativity),
(ii) `d x y = 0` iff `x = y` (identity of indiscernibles),
(iii) `d x y = d y x` (symmetry), and (iv)
`d x z ≤ d x y + d y z` (triangle inequality). The pair `(X, d)` is a
metric space. -/


lemma recovered_1 (X : Type u) [MetricSpace X] :
    MetricAxioms X (fun x y => dist x y) := by
  first
  | exact _root_.metricSpace_metricAxioms
  | solve | apply _root_.metricSpace_metricAxioms <;> assumption

#print axioms recovered_1

theorem recovered_2 (X : Type u) (d : X → X → ℝ) :
    MetricAxioms X d ↔ ∃ inst : MetricSpace X, inst.dist = d := by
  first
  | exact _root_.metricAxioms_iff_metricSpace
  | solve | apply _root_.metricAxioms_iff_metricSpace <;> assumption

#print axioms recovered_2

theorem recovered_3 (x y : ℝ) : dist x y = |x - y| := by
  first
  | exact _root_.real_standard_metric
  | solve | apply _root_.real_standard_metric <;> assumption

#print axioms recovered_3

noncomputable def recovered_4 (x y : ℝ) : ℝ :=
  |x - y| / (|x - y| + 1)


example : @recovered_4 = @_root_.realNonstandardDist := rfl
#print axioms recovered_4

lemma recovered_5 :
    (∀ x y, 0 ≤ realNonstandardDist x y) ∧
      (∀ x, realNonstandardDist x x = 0) ∧
      (∀ x y, realNonstandardDist x y = realNonstandardDist y x) ∧
      (∀ x y z, realNonstandardDist x z ≤
        realNonstandardDist x y + realNonstandardDist y z) ∧
      (∀ x y, realNonstandardDist x y < 1) := by
  first
  | exact _root_.realNonstandardDist_metric_axioms
  | solve | apply _root_.realNonstandardDist_metric_axioms <;> assumption

#print axioms recovered_5

lemma recovered_6 (n : ℕ) (x y : Fin n → ℝ) :
    (∑ k : Fin n, x k * y k) ^ 2 ≤
      (∑ k : Fin n, (x k) ^ 2) * (∑ k : Fin n, (y k) ^ 2) := by
  first
  | exact _root_.cauchySchwarz_fin
  | solve | apply _root_.cauchySchwarz_fin <;> assumption

#print axioms recovered_6

noncomputable def recovered_7 (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2)


example : @recovered_7 = @_root_.euclideanStandardDist := rfl
#print axioms recovered_7

lemma recovered_8 (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x y = dist x y := by
  first
  | exact _root_.euclideanStandardDist_eq_dist
  | solve | apply _root_.euclideanStandardDist_eq_dist <;> assumption

#print axioms recovered_8

lemma recovered_9 (n : ℕ)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x z ≤
      euclideanStandardDist n x y + euclideanStandardDist n y z := by
  first
  | exact _root_.euclideanStandardDist_triangle
  | solve | apply _root_.euclideanStandardDist_triangle <;> assumption

#print axioms recovered_9

lemma recovered_10 (z₁ z₂ : ℂ) :
    dist z₁ z₂ = ‖z₁ - z₂‖ := by
  first
  | exact _root_.complex_dist_eq_abs
  | solve | apply _root_.complex_dist_eq_abs <;> assumption

#print axioms recovered_10

lemma recovered_11 (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  first
  | exact _root_.complex_abs_sq
  | solve | apply _root_.complex_abs_sq <;> assumption

#print axioms recovered_11

noncomputable def recovered_12 {X : Type u} [DecidableEq X] (x y : X) : ℝ :=
  if x = y then 0 else 1


example : @recovered_12 = @_root_.discreteDist := rfl
#print axioms recovered_12

lemma recovered_13 {X : Type u} [DecidableEq X] (x y : X) :
    0 ≤ discreteDist x y := by
  first
  | exact _root_.discreteDist_nonneg
  | solve | apply _root_.discreteDist_nonneg <;> assumption

#print axioms recovered_13

lemma recovered_14 {X : Type u} [DecidableEq X] (x y : X) :
    discreteDist x y = 0 ↔ x = y := by
  first
  | exact _root_.discreteDist_eq_zero_iff
  | solve | apply _root_.discreteDist_eq_zero_iff <;> assumption

#print axioms recovered_14

lemma recovered_15 {X : Type u} [DecidableEq X]
    (x y z : X) :
    discreteDist x z ≤ discreteDist x y + discreteDist y z := by
  first
  | exact _root_.discreteDist_triangle
  | solve | apply _root_.discreteDist_triangle <;> assumption

#print axioms recovered_15

lemma recovered_16 (X : Type u) [DecidableEq X] :
    MetricAxioms X (fun x y => discreteDist x y) := by
  first
  | exact _root_.discreteDist_metricAxioms
  | solve | apply _root_.discreteDist_metricAxioms <;> assumption

#print axioms recovered_16

theorem recovered_17 (X : Type u) [DecidableEq X] :
    ∃ inst : MetricSpace X,
      inst.dist = (fun x y : X => discreteDist x y) := by
  first
  | exact _root_.discreteDist_metric_space
  | solve | apply _root_.discreteDist_metric_space <;> assumption

#print axioms recovered_17

lemma recovered_18 {a b : ℝ}
    (f g : ContinuousMap (Set.Icc a b) ℝ) :
    dist f g = ‖f - g‖ := by
  first
  | exact _root_.continuous_interval_dist_eq_uniform
  | solve | apply _root_.continuous_interval_dist_eq_uniform <;> assumption

#print axioms recovered_18

abbrev recovered_19 (r : ℝ) :=
  {p : EuclideanSpace ℝ (Fin 3) // dist p 0 = r}


example : @recovered_19 = @_root_.spherePoints := rfl
#print axioms recovered_19

noncomputable def recovered_20
    (x y : spherePoints 1) : ℝ :=
  Real.arccos (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)))


example : @recovered_20 = @_root_.greatCircleDist := rfl
#print axioms recovered_20

lemma recovered_21 (x : spherePoints 1) :
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  first
  | exact _root_.spherePoints_norm_eq_one
  | solve | apply _root_.spherePoints_norm_eq_one <;> assumption

#print axioms recovered_21

lemma recovered_22 (x y : spherePoints 1) :
    greatCircleDist x y =
      InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin 3))
        (y : EuclideanSpace ℝ (Fin 3)) := by
  first
  | exact _root_.greatCircleDist_eq_angle
  | solve | apply _root_.greatCircleDist_eq_angle <;> assumption

#print axioms recovered_22

lemma recovered_23 (x y z : spherePoints 1) :
    greatCircleDist x z ≤ greatCircleDist x y + greatCircleDist y z := by
  first
  | exact _root_.greatCircleDist_triangle
  | solve | apply _root_.greatCircleDist_triangle <;> assumption

#print axioms recovered_23

lemma recovered_24 :
    (∀ x y : spherePoints 1, 0 ≤ greatCircleDist x y) ∧
      (∀ x : spherePoints 1, greatCircleDist x x = 0) ∧
      (∀ x y : spherePoints 1, greatCircleDist x y = greatCircleDist y x) ∧
      (∀ x y z : spherePoints 1, greatCircleDist x z ≤
        greatCircleDist x y + greatCircleDist y z) := by
  first
  | exact _root_.greatCircleDist_metric_axioms
  | solve | apply _root_.greatCircleDist_metric_axioms <;> assumption

#print axioms recovered_24

noncomputable def recovered_25 (r : ℝ)
    (x y : spherePoints r) : ℝ :=
  r * Real.arccos
    (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) / (r ^ 2))

/-  Proposition 7.1.10: For a metric space `(X, d)` and subset `Y ⊆ X`, the
restriction of the distance function to `Y × Y` defines a metric on `Y`. -/

example : @recovered_25 = @_root_.greatCircleDistOfRadius := rfl
#print axioms recovered_25

def recovered_26 {X : Type u} [MetricSpace X] (Y : Set X) :
    MetricSpace {x : X // x ∈ Y} := by
  infer_instance

/-  Definition 7.1.11: For a metric space `(X, d)` and subset `Y ⊆ X`, the
restriction of `d` to `Y × Y` endows `Y` with the subspace metric. -/

example : @recovered_26 = @_root_.restricted_dist_metric := rfl
#print axioms recovered_26

def recovered_27 {X : Type u} [MetricSpace X] (Y : Set X) :
    MetricSpace {x : X // x ∈ Y} :=
  restricted_dist_metric Y

/-  The subspace metric agrees with the standard metric structure that `mathlib`
provides on the subtype `Y`. -/

example : @recovered_27 = @_root_.subspaceMetric := rfl
#print axioms recovered_27

lemma recovered_28 {X : Type u} [MetricSpace X] (Y : Set X) :
    subspaceMetric (X := X) Y =
      (inferInstance : MetricSpace {x : X // x ∈ Y}) := by
  first
  | exact _root_.subspaceMetric_eq_subtype
  | solve | apply _root_.subspaceMetric_eq_subtype <;> assumption

#print axioms recovered_28

def recovered_29 {X : Type u} [MetricSpace X] (S : Set X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B


example : @recovered_29 = @_root_.boundedSubset := rfl
#print axioms recovered_29

def recovered_30 {X : Type u} [MetricSpace X] : Prop :=
  boundedSubset (X := X) (S := Set.univ)

/-  The book's boundedness agrees with the standard bornological notion in a
metric space. -/

example : @recovered_30 = @_root_.boundedSpace := rfl
#print axioms recovered_30

lemma recovered_31 {X : Type u} [MetricSpace X] [Nonempty X] (S : Set X) :
    boundedSubset (X := X) S ↔ Bornology.IsBounded S := by
  first
  | exact _root_.boundedSubset_iff_isBounded
  | solve | apply _root_.boundedSubset_iff_isBounded <;> assumption

#print axioms recovered_31
end Section01
end Chap07



end Recovery_F_b0541dcd6b1f279412be48f3
