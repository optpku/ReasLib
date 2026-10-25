import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap01.Definition_1_37
import Mathlib.Analysis.Normed.Lp.PiLp
import ReasLib.Analysis.Normed.Lp.PiLp
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_d8ea8d2faa228212dfef9d9b



                                                                               

open scoped BigOperators
open WithLp (toLp)

noncomputable section

universe u v

variable {ι : Type u} [Fintype ι] {E : ι → Type v}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, NormedSpace ℝ (E i)]

                                                                               
                                                   
                                                                                                 
                                                                      

def recovered_0 (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) : ℝ :=
  ‖WithLp.toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i)‖

                                                                                               
                              

example : @recovered_0 = (by first | exact @_root_.compositeWeightedL2Norm | (apply _root_.compositeWeightedL2Norm <;> assumption) | (intros; apply _root_.compositeWeightedL2Norm <;> assumption)) := rfl
#print axioms recovered_0

def recovered_1 (ω : ι → Set.Ioi (0 : ℝ)) :
    (∀ i, E i) ≃ₗ[ℝ] PiLp (2 : ENNReal) E where
  toFun u := toLp (2 : ENNReal) (fun i ↦ Real.sqrt (ω i : ℝ) • u i)
  invFun x i := (Real.sqrt (ω i : ℝ))⁻¹ • x i
  left_inv u := by
    ext i
    have hs : Real.sqrt (ω i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (ω i).2).ne'
    simp [hs]
  right_inv x := by
    ext i
    have hs : Real.sqrt (ω i : ℝ) ≠ 0 := (Real.sqrt_pos.2 (ω i).2).ne'
    simp [hs]
  map_add' u w := by
    ext i
    simp [smul_add]
  map_smul' c u := by
    ext i
    simp [smul_smul, mul_comm]

                                                                                            
                   

example : @recovered_1 = (by first | exact @_root_.compositeWeightedL2LinearEquivToPiLp | (apply _root_.compositeWeightedL2LinearEquivToPiLp <;> assumption) | (intros; apply _root_.compositeWeightedL2LinearEquivToPiLp <;> assumption)) := rfl
#print axioms recovered_1

theorem recovered_2
    (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) :
    ‖compositeWeightedL2LinearEquivToPiLp ω u‖ = compositeWeightedL2Norm ω u := by
  first
  | exact _root_.norm_compositeWeightedL2LinearEquivToPiLp_eq
  | exact _root_.norm_compositeWeightedL2LinearEquivToPiLp_eq (ω := ω) (u := u)
  | solve | apply _root_.norm_compositeWeightedL2LinearEquivToPiLp_eq <;> assumption
  | solve | symm; apply _root_.norm_compositeWeightedL2LinearEquivToPiLp_eq <;> assumption

#print axioms recovered_2
omit [Fintype ι] in
                                                                                                  
                                                                            

lemma recovered_3
    (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) (i : ι) :
    ‖Real.sqrt (ω i : ℝ) • u i‖ ^ (2 : ℕ) = (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ) := by
  first
  | exact _root_.rescaledComponentNormSq
  | exact _root_.rescaledComponentNormSq (ω := ω) (u := u) (i := i)
  | solve | apply _root_.rescaledComponentNormSq <;> assumption
  | solve | symm; apply _root_.rescaledComponentNormSq <;> assumption

#print axioms recovered_3

theorem recovered_4 (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) :
    compositeWeightedL2Norm ω u = √(∑ i, (ω i : ℝ) * ‖u i‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.compositeWeightedL2Norm_def
  | exact _root_.compositeWeightedL2Norm_def (ω := ω) (u := u)
  | solve | apply _root_.compositeWeightedL2Norm_def <;> assumption
  | solve | symm; apply _root_.compositeWeightedL2Norm_def <;> assumption

#print axioms recovered_4

theorem recovered_5
    (ω : ι → Set.Ioi (0 : ℝ)) (x : PiLp (2 : ENNReal) E) :
    compositeWeightedL2Norm ω ((compositeWeightedL2LinearEquivToPiLp ω).symm x) = ‖x‖ := by
  first
  | exact _root_.compositeWeightedL2Norm_linearEquivToPiLp_symm_eq
  | exact _root_.compositeWeightedL2Norm_linearEquivToPiLp_symm_eq (ω := ω) (x := x)
  | solve | apply _root_.compositeWeightedL2Norm_linearEquivToPiLp_symm_eq <;> assumption
  | solve | symm; apply _root_.compositeWeightedL2Norm_linearEquivToPiLp_symm_eq <;> assumption

#print axioms recovered_5

theorem recovered_6 (ω : ι → Set.Ioi (0 : ℝ)) (u : ∀ i, E i) :
    compositeWeightedL2Norm ω u = 0 ↔ u = 0 := by
  first
  | exact _root_.compositeWeightedL2Norm_eq_zero_iff
  | exact _root_.compositeWeightedL2Norm_eq_zero_iff (ω := ω) (u := u)
  | solve | apply _root_.compositeWeightedL2Norm_eq_zero_iff <;> assumption
  | solve | symm; apply _root_.compositeWeightedL2Norm_eq_zero_iff <;> assumption

#print axioms recovered_6
end



end Recovery_F_d8ea8d2faa228212dfef9d9b
