import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap07.section01
import ReasLib.Analysis.MetricSpace.Axioms
import ReasLib.Analysis.MetricSpace.Bounded
import ReasLib.Analysis.MetricSpace.BoundedTransform
import ReasLib.Analysis.MetricSpace.Discrete
import ReasLib.Geometry.Euclidean.GreatCircle
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_b0541dcd6b1f279412be48f3



open scoped BigOperators RealInnerProductSpace

universe u

section Chap07
section Section01

                                                         
                                                           
                                                          
                                          
                                                                     
                

structure recovered_structure_0 (X : Type u) (d : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

                                                                            

theorem recovered_structure_equivalence_0 (X : Type u) (d : X → X → ℝ) : recovered_structure_0 (X := X) (d := d) ↔ (_root_.MetricAxioms (X := X) d) := by
  constructor
  · intro h
    exact { eq_zero_iff := h.eq_zero, comm := h.symm, triangle := h.triangle, nonneg := h.nonneg }
  · intro h
    exact { nonneg := h.nonneg, eq_zero := h.eq_zero_iff, symm := h.comm, triangle := h.triangle }

#print axioms recovered_structure_equivalence_0
abbrev MetricAxioms := @recovered_structure_0

lemma recovered_1 (X : Type u) [MetricSpace X] :
    MetricAxioms X (fun x y => dist x y) := by
  refine ⟨?nonneg, ?eq_zero, ?symm, ?triangle⟩
  · intro x y
    simp
  · intro x y
    simp
  · intro x y
    simpa using (dist_comm (x := x) (y := y))
  · intro x y z
    simpa using dist_triangle x y z

#print axioms recovered_1
alias «metricSpace_metricAxioms» := recovered_1

theorem recovered_2 (X : Type u) (d : X → X → ℝ) :
    MetricAxioms X d ↔ ∃ inst : MetricSpace X, inst.dist = d := by
  constructor
  · intro h
    classical
    let inst : MetricSpace X :=
      { dist := d
        dist_self := by
          intro x
          exact (h.eq_zero x x).2 rfl
        dist_comm := h.symm
        dist_triangle := h.triangle
        eq_of_dist_eq_zero := by
          intro x y hxy
          exact (h.eq_zero x y).1 hxy }
    exact ⟨inst, rfl⟩
  · rintro ⟨inst, hdist⟩
    subst hdist
    let _ : MetricSpace X := inst
    simpa using (metricSpace_metricAxioms (X := X))

#print axioms recovered_2
alias «metricAxioms_iff_metricSpace» := recovered_2

theorem recovered_3 (x y : ℝ) : dist x y = |x - y| := by
  first
  | exact _root_.Real.dist_eq
  | exact _root_.Real.dist_eq (x := x) (y := y)
  | solve | apply _root_.Real.dist_eq <;> assumption
  | solve | symm; apply _root_.Real.dist_eq <;> assumption

#print axioms recovered_3
alias «real_standard_metric» := recovered_3

noncomputable def recovered_4 (x y : ℝ) : ℝ :=
  |x - y| / (|x - y| + 1)


example : @recovered_4 = (by first | exact @_root_.realNonstandardDist | (apply _root_.realNonstandardDist <;> assumption) | (intros; apply _root_.realNonstandardDist <;> assumption)) := rfl
#print axioms recovered_4
noncomputable abbrev realNonstandardDist (x y : ℝ) : ℝ :=
  |x - y| / (|x - y| + 1)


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
  | solve | symm; apply _root_.realNonstandardDist_metric_axioms <;> assumption

#print axioms recovered_5
alias «realNonstandardDist_metric_axioms» := recovered_5

lemma recovered_6 (n : ℕ) (x y : Fin n → ℝ) :
    (∑ k : Fin n, x k * y k) ^ 2 ≤
      (∑ k : Fin n, (x k) ^ 2) * (∑ k : Fin n, (y k) ^ 2) := by
  first
  | exact _root_.Finset.sum_mul_sq_le_sq_mul_sq
  | exact _root_.Finset.sum_mul_sq_le_sq_mul_sq (n := n) (x := x) (y := y)
  | solve | apply _root_.Finset.sum_mul_sq_le_sq_mul_sq <;> assumption
  | solve | symm; apply _root_.Finset.sum_mul_sq_le_sq_mul_sq <;> assumption

#print axioms recovered_6
alias «cauchySchwarz_fin» := recovered_6

noncomputable def recovered_7 (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2)


theorem recovered_owner_equation_7 (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : recovered_7 (n := n) (x := x) (y := y) = (_root_.Dist.dist x y) := by
  simp [recovered_7, EuclideanSpace.dist_eq, Real.dist_eq]

#print axioms recovered_owner_equation_7
#print axioms recovered_7
noncomputable abbrev euclideanStandardDist (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2)


lemma recovered_8 (n : ℕ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x y = dist x y := by
  classical
  have hnorm :
      ‖x - y‖ ^ 2 = ∑ k : Fin n, (x k - y k) ^ 2 := by
    simpa [Real.norm_eq_abs] using
      (EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (n := Fin n) (x - y))
  calc
    euclideanStandardDist n x y
        = Real.sqrt (∑ k : Fin n, (x k - y k) ^ 2) := rfl
    _ = Real.sqrt (‖x - y‖ ^ 2) := by
      simpa using congrArg Real.sqrt hnorm.symm
    _ = |‖x - y‖| := by
      simp
    _ = ‖x - y‖ := by
      have hnonneg : 0 ≤ ‖x - y‖ := norm_nonneg _
      simp [abs_of_nonneg hnonneg]
    _ = dist x y := by
      simp [dist_eq_norm]

#print axioms recovered_8
alias «euclideanStandardDist_eq_dist» := recovered_8

lemma recovered_9 (n : ℕ)
    (x y z : EuclideanSpace ℝ (Fin n)) :
    euclideanStandardDist n x z ≤
      euclideanStandardDist n x y + euclideanStandardDist n y z := by
  simpa [euclideanStandardDist_eq_dist] using (dist_triangle x y z)

#print axioms recovered_9
alias «euclideanStandardDist_triangle» := recovered_9

lemma recovered_10 (z₁ z₂ : ℂ) :
    dist z₁ z₂ = ‖z₁ - z₂‖ := by
  first
  | exact _root_.Complex.dist_eq
  | exact _root_.Complex.dist_eq (z₁ := z₁) (z₂ := z₂)
  | solve | apply _root_.Complex.dist_eq <;> assumption
  | solve | symm; apply _root_.Complex.dist_eq <;> assumption

#print axioms recovered_10
alias «complex_dist_eq_abs» := recovered_10

lemma recovered_11 (z : ℂ) :
    ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa [Complex.normSq, pow_two] using (Complex.sq_norm z)

#print axioms recovered_11
alias «complex_abs_sq» := recovered_11

noncomputable def recovered_12 {X : Type u} [DecidableEq X] (x y : X) : ℝ :=
  if x = y then 0 else 1


theorem recovered_owner_equation_12 {X : Type u} [DecidableEq X] (x y : X) : recovered_12 (X := X) (x := x) (y := y) = (_root_.discreteMetric x y) := by
  classical
  simp [recovered_12, _root_.discreteMetric]

#print axioms recovered_owner_equation_12
#print axioms recovered_12
noncomputable abbrev discreteDist {X : Type u} [DecidableEq X] (x y : X) : ℝ :=
  if x = y then 0 else 1


lemma recovered_13 {X : Type u} [DecidableEq X] (x y : X) :
    0 ≤ discreteDist x y := by
  by_cases h : x = y <;> simp [discreteDist, h]

#print axioms recovered_13
alias «discreteDist_nonneg» := recovered_13

lemma recovered_14 {X : Type u} [DecidableEq X] (x y : X) :
    discreteDist x y = 0 ↔ x = y := by
  by_cases h : x = y <;> simp [discreteDist, h]

#print axioms recovered_14
alias «discreteDist_eq_zero_iff» := recovered_14

lemma recovered_15 {X : Type u} [DecidableEq X]
    (x y z : X) :
    discreteDist x z ≤ discreteDist x y + discreteDist y z := by
  classical
  by_cases hxz : x = z
  · subst hxz
    have h :=
      add_nonneg (discreteDist_nonneg (x := x) (y := y))
        (discreteDist_nonneg (x := y) (y := x))
    simpa [discreteDist] using h
  · have hxz' : discreteDist x z = 1 := by simp [discreteDist, hxz]
    by_cases hxy : x = y
    · have hyz : y ≠ z := by
        intro hyz; exact hxz (hxy.trans hyz)
      have hyz' : discreteDist y z = 1 := by simp [discreteDist, hyz]
      have hxy' : discreteDist x y = 0 := by simp [discreteDist, hxy]
      linarith [hxz', hxy', hyz']
    · have hxy' : discreteDist x y = 1 := by simp [discreteDist, hxy]
      by_cases hyz : y = z
      · have hyz' : discreteDist y z = 0 := by simp [discreteDist, hyz]
        linarith [hxz', hxy', hyz']
      · have hyz' : discreteDist y z = 1 := by simp [discreteDist, hyz]
        linarith [hxz', hxy', hyz']

#print axioms recovered_15
alias «discreteDist_triangle» := recovered_15

lemma recovered_16 (X : Type u) [DecidableEq X] :
    MetricAxioms X (fun x y => discreteDist x y) := by
  classical
  refine ⟨?nonneg, ?eq_zero, ?symm, ?triangle⟩
  · intro x y
    exact discreteDist_nonneg (x := x) (y := y)
  · intro x y
    simpa using (discreteDist_eq_zero_iff (x := x) (y := y))
  · intro x y
    by_cases h : x = y <;> simp [discreteDist, h, eq_comm]
  · intro x y z
    simpa using (discreteDist_triangle (x := x) (y := y) (z := z))

#print axioms recovered_16
alias «discreteDist_metricAxioms» := recovered_16

theorem recovered_17 (X : Type u) [DecidableEq X] :
    ∃ inst : MetricSpace X,
      inst.dist = (fun x y : X => discreteDist x y) := by
  classical
  refine
    (metricAxioms_iff_metricSpace (X := X)
        (d := fun x y : X => discreteDist x y)).1 ?_
  exact discreteDist_metricAxioms (X := X)

#print axioms recovered_17
alias «discreteDist_metric_space» := recovered_17

lemma recovered_18 {a b : ℝ}
    (f g : ContinuousMap (Set.Icc a b) ℝ) :
    dist f g = ‖f - g‖ := by
  first
  | exact _root_.dist_eq_norm
  | exact _root_.dist_eq_norm (a := a) (b := b) (f := f) (g := g)
  | solve | apply _root_.dist_eq_norm <;> assumption
  | solve | symm; apply _root_.dist_eq_norm <;> assumption

#print axioms recovered_18
alias «continuous_interval_dist_eq_uniform» := recovered_18

abbrev recovered_19 (r : ℝ) :=
  {p : EuclideanSpace ℝ (Fin 3) // dist p 0 = r}


theorem recovered_owner_equation_19 (r : ℝ) : recovered_19 (r := r) = ({p : EuclideanSpace ℝ (Fin 3) // p ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r}) := by
  rfl

#print axioms recovered_owner_equation_19
#print axioms recovered_19
abbrev spherePoints (r : ℝ) :=
  {p : EuclideanSpace ℝ (Fin 3) // dist p 0 = r}


noncomputable def recovered_20
    (x y : spherePoints 1) : ℝ :=
  Real.arccos (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)))


example : @recovered_20 = (by first | exact @_root_.greatCircleDist | (apply _root_.greatCircleDist <;> assumption) | (intros; apply _root_.greatCircleDist <;> assumption)) := rfl
#print axioms recovered_20
noncomputable abbrev greatCircleDist
    (x y : spherePoints 1) : ℝ :=
  Real.arccos (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)))


lemma recovered_21 (x : spherePoints 1) :
    ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  first
  | exact _root_.norm_eq_of_mem_sphere
  | exact _root_.norm_eq_of_mem_sphere (x := x)
  | solve | apply _root_.norm_eq_of_mem_sphere <;> assumption
  | solve | symm; apply _root_.norm_eq_of_mem_sphere <;> assumption

#print axioms recovered_21
alias «spherePoints_norm_eq_one» := recovered_21

lemma recovered_22 (x y : spherePoints 1) :
    greatCircleDist x y =
      InnerProductGeometry.angle (x : EuclideanSpace ℝ (Fin 3))
        (y : EuclideanSpace ℝ (Fin 3)) := by
  first
  | exact _root_.greatCircleDist_eq_angle
  | exact _root_.greatCircleDist_eq_angle (x := x) (y := y)
  | solve | apply _root_.greatCircleDist_eq_angle <;> assumption
  | solve | symm; apply _root_.greatCircleDist_eq_angle <;> assumption

#print axioms recovered_22
alias «greatCircleDist_eq_angle» := recovered_22

lemma recovered_23 (x y z : spherePoints 1) :
    greatCircleDist x z ≤ greatCircleDist x y + greatCircleDist y z := by
  first
  | exact _root_.greatCircleDist_triangle
  | exact _root_.greatCircleDist_triangle (x := x) (y := y) (z := z)
  | solve | apply _root_.greatCircleDist_triangle <;> assumption
  | solve | symm; apply _root_.greatCircleDist_triangle <;> assumption

#print axioms recovered_23
alias «greatCircleDist_triangle» := recovered_23

lemma recovered_24 :
    (∀ x y : spherePoints 1, 0 ≤ greatCircleDist x y) ∧
      (∀ x : spherePoints 1, greatCircleDist x x = 0) ∧
      (∀ x y : spherePoints 1, greatCircleDist x y = greatCircleDist y x) ∧
      (∀ x y z : spherePoints 1, greatCircleDist x z ≤
        greatCircleDist x y + greatCircleDist y z) := by
  first
  | exact _root_.greatCircleDist_metric_axioms
  | solve | apply _root_.greatCircleDist_metric_axioms <;> assumption
  | solve | symm; apply _root_.greatCircleDist_metric_axioms <;> assumption

#print axioms recovered_24
alias «greatCircleDist_metric_axioms» := recovered_24

noncomputable def recovered_25 (r : ℝ)
    (x y : spherePoints r) : ℝ :=
  r * Real.arccos
    (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) / (r ^ 2))

                                                                           
                                                                           

example : @recovered_25 = (by first | exact @_root_.greatCircleDistOfRadius | (apply _root_.greatCircleDistOfRadius <;> assumption) | (intros; apply _root_.greatCircleDistOfRadius <;> assumption)) := rfl
#print axioms recovered_25
noncomputable abbrev greatCircleDistOfRadius (r : ℝ)
    (x y : spherePoints r) : ℝ :=
  r * Real.arccos
    (inner (𝕜 := ℝ) (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3)) / (r ^ 2))

                                                                           
                                                                           

def recovered_26 {X : Type u} [MetricSpace X] (Y : Set X) :
    MetricSpace {x : X // x ∈ Y} := by
  infer_instance

                                                                          
                                                                     

example : @recovered_26 = (by first | exact @_root_.Subtype.metricSpace | (apply _root_.Subtype.metricSpace <;> assumption) | (intros; apply _root_.Subtype.metricSpace <;> assumption)) := rfl
#print axioms recovered_26
abbrev restricted_dist_metric {X : Type u} [MetricSpace X] (Y : Set X) :
    MetricSpace {x : X // x ∈ Y} := by
  infer_instance

                                                                          
                                                                     

def recovered_27 {X : Type u} [MetricSpace X] (Y : Set X) :
    MetricSpace {x : X // x ∈ Y} :=
  restricted_dist_metric Y

                                                                                
                               

example : @recovered_27 = (by first | exact @_root_.Subtype.metricSpace | (apply _root_.Subtype.metricSpace <;> assumption) | (intros; apply _root_.Subtype.metricSpace <;> assumption)) := rfl
#print axioms recovered_27
abbrev subspaceMetric {X : Type u} [MetricSpace X] (Y : Set X) :
    MetricSpace {x : X // x ∈ Y} :=
  restricted_dist_metric Y

                                                                                
                               

lemma recovered_28 {X : Type u} [MetricSpace X] (Y : Set X) :
    subspaceMetric (X := X) Y =
      (inferInstance : MetricSpace {x : X // x ∈ Y}) := by
  rfl

#print axioms recovered_28
alias «subspaceMetric_eq_subtype» := recovered_28

def recovered_29 {X : Type u} [MetricSpace X] (S : Set X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B


theorem recovered_owner_equation_29 {X : Type u} [MetricSpace X] (S : Set X) : recovered_29 (X := X) (S := S) = (_root_.Metric.HasBoundedCenter S) := by
  rfl

#print axioms recovered_owner_equation_29
#print axioms recovered_29
abbrev boundedSubset {X : Type u} [MetricSpace X] (S : Set X) : Prop :=
  ∃ p : X, ∃ B : ℝ, ∀ x ∈ S, dist p x ≤ B


def recovered_30 {X : Type u} [MetricSpace X] : Prop :=
  boundedSubset (X := X) (S := Set.univ)

                                                                            
                

theorem recovered_owner_equation_30 {X : Type u} [MetricSpace X] : recovered_30 (X := X) = (_root_.Metric.HasBoundedCenter (Set.univ : Set X)) := by
  rfl

#print axioms recovered_owner_equation_30
#print axioms recovered_30
abbrev boundedSpace {X : Type u} [MetricSpace X] : Prop :=
  boundedSubset (X := X) (S := Set.univ)

                                                                            
                

lemma recovered_31 {X : Type u} [MetricSpace X] [Nonempty X] (S : Set X) :
    boundedSubset (X := X) S ↔ Bornology.IsBounded S := by
  first
  | exact _root_.Metric.hasBoundedCenter_iff_isBounded
  | exact _root_.Metric.hasBoundedCenter_iff_isBounded (X := X) (S := S)
  | solve | apply _root_.Metric.hasBoundedCenter_iff_isBounded <;> assumption
  | solve | symm; apply _root_.Metric.hasBoundedCenter_iff_isBounded <;> assumption

#print axioms recovered_31
alias «boundedSubset_iff_isBounded» := recovered_31
end Section01
end Chap07



end Recovery_F_b0541dcd6b1f279412be48f3
