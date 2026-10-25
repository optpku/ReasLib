import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_18
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_17
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Analysis.Matrix.PosDef
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_5aadd5730313563982a28099

open _root_.Matrix


                                                                               

open Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ}

namespace Matrix

                                                                      
                                 

abbrev recovered_0 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) : ℝ :=
  let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
  letI := qSeminormed
  let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
  letI := qNormed
  letI : Norm (Fin n → ℝ) := qNormed.toNorm
  letI := Q.toInnerProductSpace hQ.posSemidef
  ‖x‖


example : @Matrix.recovered_0 = (by first | exact @_root_.Matrix.qNorm | (apply _root_.Matrix.qNorm <;> assumption) | (intros; apply _root_.Matrix.qNorm <;> assumption)) := rfl
#print axioms Matrix.recovered_0
abbrev qNorm (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) : ℝ :=
  let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
  letI := qSeminormed
  let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
  letI := qNormed
  letI : Norm (Fin n → ℝ) := qNormed.toNorm
  letI := Q.toInnerProductSpace hQ.posSemidef
  ‖x‖

end Matrix

                                                                                             
                                                                                                   
#check (EuclideanSpace.norm_eq : ∀ x : EuclideanSpace ℝ (Fin n),
  ‖x‖ = Real.sqrt (∑ i, ‖x i‖ ^ (2 : ℕ)))

                                                                                                 
                                                 
                                                                                           

theorem recovered_1 (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = √(∑ i, x i ^ (2 : ℕ)) := by
  first
  | exact _root_.euclideanSpace_norm_eq_sqrt_sum_sq
  | exact _root_.euclideanSpace_norm_eq_sqrt_sum_sq (x := x)
  | solve | apply _root_.euclideanSpace_norm_eq_sqrt_sum_sq <;> assumption
  | solve | symm; apply _root_.euclideanSpace_norm_eq_sqrt_sum_sq <;> assumption

#print axioms recovered_1
alias «euclideanSpace_norm_eq_sqrt_sum_sq» := recovered_1

theorem recovered_2 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef)
    (x : Fin n → ℝ) :
    let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
    letI := qSeminormed
    let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
    letI := qNormed
    letI : Norm (Fin n → ℝ) := qNormed.toNorm
    letI : InnerProductSpace ℝ (Fin n → ℝ) := Q.toInnerProductSpace hQ.posSemidef
    ‖x‖ = √(dotProduct x (Q.mulVec x)) := by
  first
  | exact _root_.norm_eq_sqrt_dotProduct_mulVec_of_posDef
  | exact _root_.norm_eq_sqrt_dotProduct_mulVec_of_posDef (Q := Q) (hQ := hQ) (x := x)
  | solve | apply _root_.norm_eq_sqrt_dotProduct_mulVec_of_posDef <;> assumption
  | solve | symm; apply _root_.norm_eq_sqrt_dotProduct_mulVec_of_posDef <;> assumption

#print axioms recovered_2
alias «norm_eq_sqrt_dotProduct_mulVec_of_posDef» := recovered_2

theorem recovered_3 (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) (x : Fin n → ℝ) :
    Q.qNorm hQ x ^ (2 : ℕ) = Q.qInner hQ x x := by
  have hnorm : Q.qNorm hQ x = √(dotProduct x (Q.mulVec x)) := by
    let qSeminormed : SeminormedAddCommGroup (Fin n → ℝ) := Q.toSeminormedAddCommGroup hQ.posSemidef
    letI := qSeminormed
    let qNormed : NormedAddCommGroup (Fin n → ℝ) := Q.toNormedAddCommGroup hQ
    letI := qNormed
    letI : Norm (Fin n → ℝ) := qNormed.toNorm
    letI : InnerProductSpace ℝ (Fin n → ℝ) := Q.toInnerProductSpace hQ.posSemidef
    change @Norm.norm (Fin n → ℝ) qNormed.toNorm x = √(dotProduct x (Q.mulVec x))
    simpa using norm_eq_sqrt_dotProduct_mulVec_of_posDef Q hQ x
  rw [hnorm, qInner_eq_dotProduct_mulVec_of_posDef Q hQ x x]
  exact Real.sq_sqrt (hQ.posSemidef.dotProduct_mulVec_nonneg x)
#print axioms recovered_3
alias «qNorm_sq_eq_qInner_self» := recovered_3


end


end Recovery_F_5aadd5730313563982a28099
