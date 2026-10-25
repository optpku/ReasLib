import Lean
import Mathlib
import Analysis2_Tao_2022.Chap07.section01
import ReasLib.MeasureTheory.Lebesgue
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f275d0576e447792de8f3cc2



section Chap07
section Section01

                                                                                           
                                                              
                                         
                                  
                                     
                                                                      
               
                                     
                                                                   
                       
                                                                                 

def recovered_0 (n : ℕ)
    (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal) : Prop :=
  (∀ Ω : Set (Fin n → ℝ), IsOpen Ω → Ω ∈ M) ∧
    (∀ Ω : Set (Fin n → ℝ), Ω ∈ M → Ωᶜ ∈ M) ∧
      (∀ Ω : ℕ → Set (Fin n → ℝ), (∀ j : ℕ, Ω j ∈ M) → (⋃ j : ℕ, Ω j) ∈ M) ∧
        (∀ Ω : ℕ → Set (Fin n → ℝ), (∀ j : ℕ, Ω j ∈ M) → (⋂ j : ℕ, Ω j) ∈ M) ∧
          (m ∅ = 0) ∧
            (∀ Ω : Set (Fin n → ℝ), Ω ∈ M → 0 ≤ m Ω ∧ m Ω ≤ ⊤) ∧
              (∀ A : ℕ → Set (Fin n → ℝ),
                (∀ j : ℕ, A j ∈ M) →
                  Pairwise (fun i j : ℕ => Disjoint (A i) (A j)) →
                    m (⋃ j : ℕ, A j) = ∑' j : ℕ, m (A j)) ∧
                (m (Set.Icc (0 : Fin n → ℝ) 1) = 1) ∧
                  (∀ (Ω : Set (Fin n → ℝ)) (x : Fin n → ℝ),
                    Ω ∈ M →
                      (fun y : Fin n → ℝ => x + y) '' Ω ∈ M ∧
                        m ((fun y : Fin n → ℝ => x + y) '' Ω) = m Ω)

                                                                                      
                                                                    
                                                                                
                                                                         
                                                                                   
                              

example : @recovered_0 = (by first | exact @_root_.MeasureTheory.Lebesgue.IsLebesgueMeasureAxioms | (apply _root_.MeasureTheory.Lebesgue.IsLebesgueMeasureAxioms <;> assumption) | (intros; apply _root_.MeasureTheory.Lebesgue.IsLebesgueMeasureAxioms <;> assumption)) := rfl
#print axioms recovered_0
abbrev IsLebesgueMeasureAxioms := @recovered_0

theorem recovered_1 (n : ℕ) :
    ∃ (M : Set (Set (Fin n → ℝ))) (m : Set (Fin n → ℝ) → ENNReal),
      IsLebesgueMeasureAxioms n M m := by
  first
  | exact _root_.MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms
  | exact _root_.MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms (n := n)
  | solve | apply _root_.MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms <;> assumption
  | solve | symm; apply _root_.MeasureTheory.Lebesgue.exists_lebesgue_measure_axioms <;> assumption

#print axioms recovered_1
end Section01
end Chap07



end Recovery_F_f275d0576e447792de8f3cc2
