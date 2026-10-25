import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_48
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_33
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_47
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_47978f28fa0b5caaea542d19





                                                                               

open WithLp (ofLp)

noncomputable section

section

variable {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ ι

                                                                                                
                                                                                            
                                                                                            
                                                                                          
                                                                                               
                                                                                                 
                                                                                          
                                                                             
                                                                                              
                                    
  

                                                                                                
                                                                                            
                                                                                                
                                                                                            
                                   
                                                                                            
                        

def recovered_0 : Seminorm ℝ E :=
  (normSeminorm ℝ (WithLp (⊤ : ENNReal) (ι → ℝ))).comp
    (((WithLp.linearEquiv (p := (⊤ : ENNReal)) (K := ℝ) (V := ι → ℝ)).symm.toLinearMap).comp
      ((WithLp.linearEquiv (p := (2 : ENNReal)) (K := ℝ) (V := ι → ℝ)).toLinearMap))

                                                                                             
                                                        
                                                                                              
             

example : @recovered_0 = (by first | exact @_root_.coordinateLinftySeminorm | (apply _root_.coordinateLinftySeminorm <;> assumption) | (intros; apply _root_.coordinateLinftySeminorm <;> assumption)) := rfl
#print axioms recovered_0

@[simp] lemma recovered_1 (x : E) :
    coordinateLinftySeminorm x = ‖x.ofLp‖ := by
  first
  | exact _root_.coordinateLinftySeminorm_apply
  | exact _root_.coordinateLinftySeminorm_apply (x := x)
  | solve | apply _root_.coordinateLinftySeminorm_apply <;> assumption
  | solve | symm; apply _root_.coordinateLinftySeminorm_apply <;> assumption

#print axioms recovered_1

lemma recovered_2 (r : ℝ) : ‖Real.sign r‖ ≤ 1 := by
  first
  | exact _root_.real_sign_norm_le_one
  | exact _root_.real_sign_norm_le_one (r := r)
  | solve | apply _root_.real_sign_norm_le_one <;> assumption
  | solve | symm; apply _root_.real_sign_norm_le_one <;> assumption

#print axioms recovered_2

lemma recovered_3 (r : ℝ) : r * Real.sign r = |r| := by
  first
  | exact _root_.real_mul_sign_eq_abs
  | exact _root_.real_mul_sign_eq_abs (r := r)
  | solve | apply _root_.real_mul_sign_eq_abs <;> assumption
  | solve | symm; apply _root_.real_mul_sign_eq_abs <;> assumption

#print axioms recovered_3

lemma recovered_4 (y : E) :
    ‖(WithLp.toLp (p := (⊤ : ENNReal)) (fun i : ι ↦ Real.sign (y.ofLp i)))‖ ≤ 1 := by
  first
  | exact _root_.coordinate_sign_vector_norm_le_one
  | exact _root_.coordinate_sign_vector_norm_le_one (y := y)
  | solve | apply _root_.coordinate_sign_vector_norm_le_one <;> assumption
  | solve | symm; apply _root_.coordinate_sign_vector_norm_le_one <;> assumption

#print axioms recovered_4

theorem recovered_5 :
    alphaDualUnitBall coordinateLinftySeminorm = (B₁[(1 : ℝ)] : Set E) := by
  first
  | exact _root_.coordinateLinftyDualUnitBall_eq_l1ClosedUnitBall
  | solve | apply _root_.coordinateLinftyDualUnitBall_eq_l1ClosedUnitBall <;> assumption
  | solve | symm; apply _root_.coordinateLinftyDualUnitBall_eq_l1ClosedUnitBall <;> assumption

#print axioms recovered_5

lemma recovered_6 (lam : ℝ) :
    (fun y : E ↦ ((lam * ‖y.ofLp‖ : ℝ) : EReal)) = alphaNormPenalty coordinateLinftySeminorm lam := by
  first
  | exact _root_.coordinateLinftyPenalty_eq_alphaNormPenalty
  | exact _root_.coordinateLinftyPenalty_eq_alphaNormPenalty (lam := lam)
  | solve | apply _root_.coordinateLinftyPenalty_eq_alphaNormPenalty <;> assumption
  | solve | symm; apply _root_.coordinateLinftyPenalty_eq_alphaNormPenalty <;> assumption

#print axioms recovered_6

theorem recovered_7
    (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[fun y : E ↦ ((lam * ‖y.ofLp‖ : ℝ) : EReal)] x =
      Set.image (fun u : E ↦ x - lam • u)
        (P[B₁[(1 : ℝ)]] (lam⁻¹ • x)) := by
  first
  | exact _root_.prox_linftyNorm_eq_sub_smul_projection_mapping_l1ClosedUnitBall
  | exact _root_.prox_linftyNorm_eq_sub_smul_projection_mapping_l1ClosedUnitBall (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_linftyNorm_eq_sub_smul_projection_mapping_l1ClosedUnitBall <;> assumption
  | solve | symm; apply _root_.prox_linftyNorm_eq_sub_smul_projection_mapping_l1ClosedUnitBall <;> assumption

#print axioms recovered_7
end


end


end Recovery_F_47978f28fa0b5caaea542d19
