import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_19
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_18
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Definition_7_9
import FirstOrderMethodsOptimization_Beck_2017.Chap07.Proposition_7_5
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_0bbc2d9deabe6554b1319a87

open _root_.Matrix





                                                                               

open scoped Function

noncomputable section

namespace Matrix

section

variable {m n : ℕ}

                                                                                      
                                                                                        
                                                                                               
                                                                              

                                                                                          
                                                                                              
       


theorem recovered_1
    (x : Fin (min m n) → ℝ) :
    (rectangularDiagonal x)ᴴ * rectangularDiagonal x =
      Matrix.diagonal
        (fun j : Fin n ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0) := by
  first
  | exact _root_.Matrix.rectangularDiagonal_conjTranspose_mul_eq_squared_tail
  | exact _root_.Matrix.rectangularDiagonal_conjTranspose_mul_eq_squared_tail (x := x)
  | solve | apply _root_.Matrix.rectangularDiagonal_conjTranspose_mul_eq_squared_tail <;> assumption
  | solve | symm; apply _root_.Matrix.rectangularDiagonal_conjTranspose_mul_eq_squared_tail <;> assumption

#print axioms Matrix.recovered_1
alias «rectangularDiagonal_conjTranspose_mul_eq_squared_tail» := Matrix.recovered_1

theorem recovered_2 (x : Fin (min m n) → ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    Antitone (fun j : Fin n ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0) := by
  first
  | exact _root_.Matrix.squared_tail_antitone
  | exact _root_.Matrix.squared_tail_antitone (x := x) (hx_nonneg := hx_nonneg) (hx_antitone := hx_antitone)
  | solve | apply _root_.Matrix.squared_tail_antitone <;> assumption
  | solve | symm; apply _root_.Matrix.squared_tail_antitone <;> assumption

#print axioms Matrix.recovered_2
alias «squared_tail_antitone» := Matrix.recovered_2

theorem recovered_3 (y : Fin n → ℝ) (hy : Antitone y) :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal y
    let hA : A.IsHermitian := by simp [A]
    hA.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ y (Fin.cast (by simp) j) := by
  first
  | exact _root_.Matrix.diagonal_eigenvalues_zero_indexed_eq
  | exact _root_.Matrix.diagonal_eigenvalues_zero_indexed_eq (y := y) (hy := hy)
  | solve | apply _root_.Matrix.diagonal_eigenvalues_zero_indexed_eq <;> assumption
  | solve | symm; apply _root_.Matrix.diagonal_eigenvalues_zero_indexed_eq <;> assumption

#print axioms Matrix.recovered_3
alias «diagonal_eigenvalues_zero_indexed_eq» := Matrix.recovered_3

theorem recovered_4
    (x : Fin (min m n) → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    singular_value_function (rectangularDiagonal x) = x := by
  first
  | exact _root_.Matrix.singular_value_function_rectangularDiagonal_eq_of_nonneg_antitone
  | exact _root_.Matrix.singular_value_function_rectangularDiagonal_eq_of_nonneg_antitone (x := x) (hx_nonneg := hx_nonneg) (hx_antitone := hx_antitone)
  | solve | apply _root_.Matrix.singular_value_function_rectangularDiagonal_eq_of_nonneg_antitone <;> assumption
  | solve | symm; apply _root_.Matrix.singular_value_function_rectangularDiagonal_eq_of_nonneg_antitone <;> assumption

#print axioms Matrix.recovered_4
alias «singular_value_function_rectangularDiagonal_eq_of_nonneg_antitone» := Matrix.recovered_4

theorem recovered_5
    (x : Fin (min m n) → ℝ) :
    ∃ X : Matrix (Fin m) (Fin n) ℝ,
      singular_value_function X = Function.descendingRearrangement (fun i ↦ |x i|) := by
  first
  | exact _root_.Matrix.exists_matrix_singular_value_eq_abs_descendingRearrangement
  | exact _root_.Matrix.exists_matrix_singular_value_eq_abs_descendingRearrangement (x := x)
  | solve | apply _root_.Matrix.exists_matrix_singular_value_eq_abs_descendingRearrangement <;> assumption
  | solve | symm; apply _root_.Matrix.exists_matrix_singular_value_eq_abs_descendingRearrangement <;> assumption

#print axioms Matrix.recovered_5
alias «exists_matrix_with_singular_value_function_eq_abs_descendingRearrangement» := Matrix.recovered_5

theorem recovered_6 :
    (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : EReal)) =
      (fun _ : (Fin (min m n) → ℝ) ↦ (0 : EReal)) ∘ singular_value_function := by
  first
  | exact _root_.Matrix.matrix_const_zero_symmetric_factorization
  | solve | apply _root_.Matrix.matrix_const_zero_symmetric_factorization <;> assumption
  | solve | symm; apply _root_.Matrix.matrix_const_zero_symmetric_factorization <;> assumption

#print axioms Matrix.recovered_6
alias «matrix_const_zero_symmetric_factorization» := Matrix.recovered_6

theorem HasAbsolutelyPermutationSymmetricSingularValueFactorization.recovered_7
    {g : Matrix (Fin m) (Fin n) ℝ → EReal}
    (hg : HasAbsolutelyPermutationSymmetricSingularValueFactorization g) :
    IsProperExtendedRealFunction g := by
  first
  | exact _root_.Matrix.HasAbsolutelyPermutationSymmetricSingularValueFactorization.isProper
  | exact _root_.Matrix.HasAbsolutelyPermutationSymmetricSingularValueFactorization.isProper (g := g) (hg := hg)
  | solve | apply _root_.Matrix.HasAbsolutelyPermutationSymmetricSingularValueFactorization.isProper <;> assumption
  | solve | symm; apply _root_.Matrix.HasAbsolutelyPermutationSymmetricSingularValueFactorization.isProper <;> assumption

#print axioms Matrix.HasAbsolutelyPermutationSymmetricSingularValueFactorization.recovered_7
alias «HasAbsolutelyPermutationSymmetricSingularValueFactorization».«isProper» := Matrix.HasAbsolutelyPermutationSymmetricSingularValueFactorization.recovered_7

abbrev IsSymmetricSpectralFunction := @_root_.Matrix.IsSymmetricSpectralFunction

instance (g : Matrix (Fin m) (Fin n) ℝ → EReal) [hg : IsSymmetricSpectralFunction g] :
    IsProperExtendedRealFunction g :=
  hg.has_absolutely_permutation_symmetric_singular_value_factorization.isProper

                                                                                                
                                                                                          
                                          
                               
                                                 

instance {g : Matrix (Fin m) (Fin n) ℝ → EReal} [IsSymmetricSpectralFunction g] :
    IsSpectralFunction g := by
  let hg : IsSymmetricSpectralFunction g := inferInstance
  rcases hg.has_absolutely_permutation_symmetric_singular_value_factorization with
    ⟨f, hf_abs, hcomp⟩
  refine
    { toIsProperExtendedRealFunction := inferInstance
      associatedFunction_exists := ?_ }
                                                                                                   
  exact
    ⟨f,
      { ne_bot := hf_abs.ne_bot
        effective_domain_nonempty := hf_abs.effective_domain_nonempty },
      hcomp⟩

                                                                                                   
                                                                                             
                                                                                        
                                                                                                  
                                                                                                   
                             

theorem recovered_11
    (g : Matrix (Fin m) (Fin n) ℝ → EReal) :
    IsSymmetricSpectralFunction g ↔
      IsProperExtendedRealFunction g ∧
        ∃ f : (Fin (min m n) → ℝ) → EReal,
          Function.IsAbsolutelyPermutationSymmetric f ∧
            g = f ∘ singular_value_function := by
  first
  | exact _root_.Matrix.isSymmetricSpectralFunction_iff_exists_associatedFunction
  | exact _root_.Matrix.isSymmetricSpectralFunction_iff_exists_associatedFunction (g := g)
  | solve | apply _root_.Matrix.isSymmetricSpectralFunction_iff_exists_associatedFunction <;> assumption
  | solve | symm; apply _root_.Matrix.isSymmetricSpectralFunction_iff_exists_associatedFunction <;> assumption

#print axioms Matrix.recovered_11
alias «isSymmetricSpectralFunction_iff_exists_associatedFunction» := Matrix.recovered_11

instance : IsSymmetricSpectralFunction (fun _ : Matrix (Fin m) (Fin n) ℝ ↦ (0 : EReal)) := by
  refine ⟨?_⟩
  let habs :
      Function.IsAbsolutelyPermutationSymmetric
        (fun _ : (Fin (min m n) → ℝ) ↦ (0 : EReal)) := inferInstance
                                                                                            
                     
  exact
    HasAbsolutelyPermutationSymmetricSingularValueFactorization.mk
      (fun _ : (Fin (min m n) → ℝ) ↦ (0 : EReal))
      habs
      matrix_const_zero_symmetric_factorization

end

end Matrix


end


end Recovery_F_0bbc2d9deabe6554b1319a87
