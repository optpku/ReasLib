import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_4
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_1
import ReasLib.Analysis.InnerProductSpace.OrthogonalGroup
import ReasLib.Analysis.Optimization.NormDependent
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_38b57479b5a4dd5d53fad1eb



                                                                               

universe u

namespace Function

section

variable {E : Type u} [NormedAddCommGroup E]

                                                                                           
                                                                                    
                                                                                                
                                                                                              
                                                                    

                             
                                                                     
                                                                               
                                                                                                

                                                                                           
                                                                                          

                                                                                  
                                                                                          
                                                                                                
                            

abbrev IsNormDependent := @_root_.Function.IsNormDependent

theorem recovered_1 (f : E → EReal) :
    IsNormDependent f ↔
      ∃ g : ℝ → EReal,
        IsProperExtendedRealFunction g ∧
          (∀ t : ℝ, t < 0 → g t = ⊤) ∧
            f = g ∘ norm := by
  first
  | exact _root_.Function.isNormDependent_iff_exists_profile
  | exact _root_.Function.isNormDependent_iff_exists_profile (f := f)
  | solve | apply _root_.Function.isNormDependent_iff_exists_profile <;> assumption
  | solve | symm; apply _root_.Function.isNormDependent_iff_exists_profile <;> assumption

#print axioms Function.recovered_1

def recovered_2 : IsNormDependent (fun _ : E ↦ (0 : EReal)) := by
  refine ⟨?_⟩
                                                                                                
  refine ⟨fun t ↦ if t < 0 then ⊤ else 0, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    ·                                           
      intro t
      by_cases ht : t < 0
      · simp [ht]
      · simp [ht]
    ·                                          
      refine ⟨0, ?_⟩
      simp [effective_domain]
  ·                                                           
    intro t ht
    simp [ht]
  ·                                                            
    funext x
    simp [Function.comp_apply, norm_nonneg]


#print axioms recovered_2
example : @recovered_2 = @_root_.Function.IsNormDependent.zero_instance := rfl
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

                                                                                                
                                        

theorem IsNormDependent.recovered_3 {f : E → EReal} (hf : IsNormDependent f) :
    IsProperExtendedRealFunction f := by
  first
  | exact _root_.Function.IsNormDependent.isProper
  | exact _root_.Function.IsNormDependent.isProper (f := f) (hf := hf)
  | solve | apply _root_.Function.IsNormDependent.isProper <;> assumption
  | solve | symm; apply _root_.Function.IsNormDependent.isProper <;> assumption

#print axioms Function.IsNormDependent.recovered_3

def recovered_4 (f : E → EReal) [hf : IsNormDependent f] : IsProperExtendedRealFunction f :=
  hf.isProper


#print axioms recovered_4
example : @recovered_4 = @_root_.Function.IsNormDependent.instIsProperExtendedRealFunction := rfl
end

section

open WithLp

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι]

local notation "E" => EuclideanSpace ℝ ι

                                                                                                  
                     

lemma recovered_5 (A : Matrix.orthogonalGroup ι ℝ) (x : ι → ℝ) :
    ‖toLp 2 (A • x)‖ = ‖toLp 2 x‖ := by
  first
  | exact _root_.Matrix.orthogonalGroup.norm_toLp_smul
  | exact _root_.Matrix.orthogonalGroup.norm_toLp_smul (A := A) (x := x)
  | solve | apply _root_.Matrix.orthogonalGroup.norm_toLp_smul <;> assumption
  | solve | symm; apply _root_.Matrix.orthogonalGroup.norm_toLp_smul <;> assumption

#print axioms Function.recovered_5

lemma recovered_6 (i0 : ι) (x : E) :
    ∃ A : Matrix.orthogonalGroup ι ℝ, toLp 2 (A • (Pi.single i0 ‖x‖ : ι → ℝ)) = x := by
  first
  | exact _root_.Matrix.orthogonalGroup.exists_smul_single_norm
  | exact _root_.Matrix.orthogonalGroup.exists_smul_single_norm (i0 := i0) (x := x)
  | solve | apply _root_.Matrix.orthogonalGroup.exists_smul_single_norm <;> assumption
  | solve | symm; apply _root_.Matrix.orthogonalGroup.exists_smul_single_norm <;> assumption

#print axioms Function.recovered_6

lemma recovered_7 {f : E → EReal} (i0 : ι)
    (hsym : IsSymmetricFunction Set.univ (f ∘ toLp 2)) {x y : E} (hxy : ‖x‖ = ‖y‖) :
    f x = f y := by
  first
  | exact _root_.Function.eq_of_same_norm_of_isSymmetricFunction
  | exact _root_.Function.eq_of_same_norm_of_isSymmetricFunction (f := f) (i0 := i0) (hsym := hsym) (x := x) (y := y) (hxy := hxy)
  | solve | apply _root_.Function.eq_of_same_norm_of_isSymmetricFunction <;> assumption
  | solve | symm; apply _root_.Function.eq_of_same_norm_of_isSymmetricFunction <;> assumption

#print axioms Function.recovered_7

theorem recovered_8 (f : E → EReal) :
    IsNormDependent f ↔ IsSymmetricFunction Set.univ (f ∘ toLp 2) := by
  first
  | exact _root_.Function.isNormDependent_iff_isSymmetricFunction
  | exact _root_.Function.isNormDependent_iff_isSymmetricFunction (f := f)
  | solve | apply _root_.Function.isNormDependent_iff_isSymmetricFunction <;> assumption
  | solve | symm; apply _root_.Function.isNormDependent_iff_isSymmetricFunction <;> assumption

#print axioms Function.recovered_8
end

end Function



end Recovery_F_38b57479b5a4dd5d53fad1eb
