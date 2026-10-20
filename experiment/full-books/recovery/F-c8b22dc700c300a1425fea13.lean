import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_12
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_21
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c8b22dc700c300a1425fea13

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name









                                                                               

universe u

noncomputable section

section

open Metric
open InnerProductSpace (toDual toDualMap)
open scoped Pointwise RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (C : Set E) (hC_nonempty : C.Nonempty) (hC_closed : IsClosed C)
  (hC_convex : Convex ℝ C)

local notation "P" => projectionPoint C hC_nonempty hC_closed hC_convex

                                                                                           
                                                    

private def recovered_0 (t : ℝ) : ℝ := (max t 0) ^ (2 : ℕ) / 2

                                                                     

example : @recovered_0 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.halfSqPosPart") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.halfSqPosPart") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.halfSqPosPart") <;> assumption)) := rfl
#print axioms recovered_0
private abbrev halfSqPosPart (t : ℝ) : ℝ := (max t 0) ^ (2 : ℕ) / 2

                                                                     

private lemma recovered_1 :
    ConvexOn ℝ Set.univ halfSqPosPart := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.convexOn_halfSqPosPart")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.convexOn_halfSqPosPart") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.convexOn_halfSqPosPart") <;> assumption

#print axioms recovered_1
alias «convexOn_halfSqPosPart» := recovered_1

private lemma recovered_2 :
    Monotone halfSqPosPart := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.monotone_halfSqPosPart")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.monotone_halfSqPosPart") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.monotone_halfSqPosPart") <;> assumption

#print axioms recovered_2
alias «monotone_halfSqPosPart» := recovered_2

private lemma recovered_3 {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ halfSqPosPart t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.differentiableAt_halfSqPosPart_of_pos")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.differentiableAt_halfSqPosPart_of_pos") (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.differentiableAt_halfSqPosPart_of_pos") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.differentiableAt_halfSqPosPart_of_pos") <;> assumption

#print axioms recovered_3
alias «differentiableAt_halfSqPosPart_of_pos» := recovered_3

private lemma recovered_4 {t : ℝ} (ht : 0 < t) :
    deriv halfSqPosPart t = t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.deriv_halfSqPosPart_of_pos")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.deriv_halfSqPosPart_of_pos") (t := t) (ht := ht)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.deriv_halfSqPosPart_of_pos") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.deriv_halfSqPosPart_of_pos") <;> assumption

#print axioms recovered_4
alias «deriv_halfSqPosPart_of_pos» := recovered_4

private lemma recovered_5
    {f : E → ℝ} {g : ℝ → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) (hg_mono : Monotone g)
    (hg_diff : DifferentiableAt ℝ g (f x)) :
    euclideanSubdifferentialAt (g ∘ f) x = (deriv g (f x)) • euclideanSubdifferentialAt f x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_comp_eq_smul")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_comp_eq_smul") (f := f) (g := g) (x := x) (hf := hf) (hg := hg) (hg_mono := hg_mono) (hg_diff := hg_diff)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_comp_eq_smul") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_comp_eq_smul") <;> assumption

#print axioms recovered_5
alias «euclideanSubdifferentialAt_comp_eq_smul» := recovered_5
include hC_nonempty hC_closed hC_convex

                                                                 
                                                             

private lemma recovered_6 (x : E) :
    euclideanSubdifferentialAt (fun y ↦ (infDist y C) ^ (2 : ℕ) / 2) x = {x - P x} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_halfSqInfDist_eq_singleton")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_halfSqInfDist_eq_singleton") (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_halfSqInfDist_eq_singleton") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.euclideanSubdifferentialAt_halfSqInfDist_eq_singleton") <;> assumption

#print axioms recovered_6
alias «euclideanSubdifferentialAt_halfSqInfDist_eq_singleton» := recovered_6

private lemma recovered_7
    {x v : E} (hx : x ∈ C) :
    v ∈ euclideanSubdifferentialAt (fun y ↦ infDist y C) x ↔
      (∀ z ∈ C, inner ℝ v (z - x) ≤ 0) ∧ ‖v‖ ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_euclideanSubdifferentialAt_infDist_of_mem_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_euclideanSubdifferentialAt_infDist_of_mem_iff") (x := x) (v := v) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_euclideanSubdifferentialAt_infDist_of_mem_iff") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_euclideanSubdifferentialAt_infDist_of_mem_iff") <;> assumption

#print axioms recovered_7
alias «mem_euclideanSubdifferentialAt_infDist_of_mem_iff» := recovered_7
section

omit hC_nonempty hC_closed hC_convex

                                                                                        
                                                                                          
           

private lemma recovered_8
    (C : Set E) {x v : E} (hx : x ∈ C) :
    v ∈ (toDualMap ℝ E) ⁻¹'
          ((LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
            N[C](x)) ∩
        closedBall (0 : E) 1 ↔
      (∀ z ∈ C, inner ℝ v (z - x) ≤ 0) ∧ ‖v‖ ≤ 1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_infDistNormalConeClosedBall_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_infDistNormalConeClosedBall_iff") (C := C) (x := x) (v := v) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_infDistNormalConeClosedBall_iff") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_22.0.mem_infDistNormalConeClosedBall_iff") <;> assumption

#print axioms recovered_8
alias «mem_infDistNormalConeClosedBall_iff» := recovered_8
end

                                                                
                                                                                       
                                                                                           
                                                                         
                                                                                           
                                                                                          
                                                    

theorem recovered_9
    {x : E} (hx : x ∉ C) :
    euclideanSubdifferentialAt (fun y ↦ infDist y C) x =
      {((infDist x C)⁻¹ : ℝ) • (x - P x)} := by
  first
  | exact _root_.euclidean_subdifferentialAt_infDist_eq_singleton_of_not_mem
  | exact _root_.euclidean_subdifferentialAt_infDist_eq_singleton_of_not_mem (x := x) (hx := hx)
  | solve | apply _root_.euclidean_subdifferentialAt_infDist_eq_singleton_of_not_mem <;> assumption
  | solve | symm; apply _root_.euclidean_subdifferentialAt_infDist_eq_singleton_of_not_mem <;> assumption

#print axioms recovered_9
alias «euclidean_subdifferentialAt_infDist_eq_singleton_of_not_mem» := recovered_9
include hC_closed hC_convex
omit hC_nonempty

                                                                                         
                                                                                        
                                                 
                                                                                           
                                                                                               
       

theorem recovered_10
    {x : E} (hx : x ∈ C) :
    euclideanSubdifferentialAt (fun y ↦ infDist y C) x =
      {v : E | ∀ z ∈ C, inner ℝ v (z - x) ≤ 0} ∩
        closedBall (0 : E) 1 := by
  first
  | exact _root_.euclidean_subdifferentialAt_infDist_eq_feasible_of_mem
  | exact _root_.euclidean_subdifferentialAt_infDist_eq_feasible_of_mem (x := x) (hx := hx)
  | solve | apply _root_.euclidean_subdifferentialAt_infDist_eq_feasible_of_mem <;> assumption
  | solve | symm; apply _root_.euclidean_subdifferentialAt_infDist_eq_feasible_of_mem <;> assumption

#print axioms recovered_10
alias «euclidean_subdifferentialAt_infDist_eq_feasibleDisplacement_inter_closedBall_of_mem» := recovered_10

theorem recovered_11
    {x : E} (hx : x ∈ C) :
    euclideanSubdifferentialAt (fun y ↦ infDist y C) x =
      (toDualMap ℝ E) ⁻¹'
          ((LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
            N[C](x)) ∩
        closedBall (0 : E) 1 := by
  first
  | exact _root_.euclidean_subdifferentialAt_infDist_eq_normalCone_of_mem
  | exact _root_.euclidean_subdifferentialAt_infDist_eq_normalCone_of_mem (x := x) (hx := hx)
  | solve | apply _root_.euclidean_subdifferentialAt_infDist_eq_normalCone_of_mem <;> assumption
  | solve | symm; apply _root_.euclidean_subdifferentialAt_infDist_eq_normalCone_of_mem <;> assumption

#print axioms recovered_11
alias «euclidean_subdifferentialAt_infDist_eq_normalCone_inter_closedBall_of_mem» := recovered_11
omit hC_closed hC_convex

end


end


end Recovery_F_c8b22dc700c300a1425fea13
