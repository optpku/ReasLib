import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_11
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Convex.NegativeRpow
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_fa1bf5a4dd7fa2211805e8cb



                                                                               

noncomputable section

                                                                                  
                                                                                       
                                                                                                
                                                                                                  
                                                     
recall conjugate_function_primal

                                                                                                 
             

def recovered_0 (p : ℝ) : ℝ → EReal :=
  fun x ↦ if 0 ≤ x then ((-(x ^ p) / p : ℝ) : EReal) else ⊤

                                                                                                
                        
                                                                         

example : @recovered_0 = (by first | exact @_root_.negative_rpow_extension | (apply _root_.negative_rpow_extension <;> assumption) | (intros; apply _root_.negative_rpow_extension <;> assumption)) := rfl
#print axioms recovered_0

theorem recovered_1
    (p x : ℝ) (hx : 0 ≤ x) :
    negative_rpow_extension p x = ((-(x ^ p) / p : ℝ) : EReal) := by
  first
  | exact _root_.negative_rpow_extension_of_nonneg
  | exact _root_.negative_rpow_extension_of_nonneg (p := p) (x := x) (hx := hx)
  | solve | apply _root_.negative_rpow_extension_of_nonneg <;> assumption
  | solve | symm; apply _root_.negative_rpow_extension_of_nonneg <;> assumption

#print axioms recovered_1

theorem recovered_2
    (p x : ℝ) (hx : x < 0) :
    negative_rpow_extension p x = ⊤ := by
  first
  | exact _root_.negative_rpow_extension_of_neg
  | exact _root_.negative_rpow_extension_of_neg (p := p) (x := x) (hx := hx)
  | solve | apply _root_.negative_rpow_extension_of_neg <;> assumption
  | solve | symm; apply _root_.negative_rpow_extension_of_neg <;> assumption

#print axioms recovered_2

lemma recovered_3
    (p y : ℝ) :
    Set.range
        (fun x : ℝ ↦ (((InnerProductSpace.toDualMap ℝ ℝ y) x : ℝ) : EReal) -
          negative_rpow_extension p x) =
      insert ⊥ ((fun x : ℝ ↦ ((x * y + x ^ p / p : ℝ) : EReal)) '' Set.Ici (0 : ℝ)) := by
  first
  | exact _root_.negativeRpowExtensionPairingRange_eq_insertBotImage
  | exact _root_.negativeRpowExtensionPairingRange_eq_insertBotImage (p := p) (y := y)
  | solve | apply _root_.negativeRpowExtensionPairingRange_eq_insertBotImage <;> assumption
  | solve | symm; apply _root_.negativeRpowExtensionPairingRange_eq_insertBotImage <;> assumption

#print axioms recovered_3

theorem recovered_4
    (p y : ℝ) :
    (negative_rpow_extension p)∗ y =
      sSup ((fun x : ℝ ↦ ((x * y + x ^ p / p : ℝ) : EReal)) '' Set.Ici (0 : ℝ)) := by
  first
  | exact _root_.negative_rpow_extension_conjugate_eq_sSup_Ici
  | exact _root_.negative_rpow_extension_conjugate_eq_sSup_Ici (p := p) (y := y)
  | solve | apply _root_.negative_rpow_extension_conjugate_eq_sSup_Ici <;> assumption
  | solve | symm; apply _root_.negative_rpow_extension_conjugate_eq_sSup_Ici <;> assumption

#print axioms recovered_4

lemma recovered_5
    (p y : ℝ) (hp0 : 0 < p) (hy0 : 0 ≤ y) :
    ∀ z : ℝ, ∃ x ∈ Set.Ici (0 : ℝ), z < x * y + x ^ p / p := by
  first
  | exact _root_.negativeRpowObjectiveAboveAnyReal_of_nonneg
  | exact _root_.negativeRpowObjectiveAboveAnyReal_of_nonneg (p := p) (y := y) (hp0 := hp0) (hy0 := hy0)
  | solve | apply _root_.negativeRpowObjectiveAboveAnyReal_of_nonneg <;> assumption
  | solve | symm; apply _root_.negativeRpowObjectiveAboveAnyReal_of_nonneg <;> assumption

#print axioms recovered_5

lemma recovered_6
    (p y : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hy : y < 0) :
    let x0 := (-y) ^ (1 / (p - 1))
    x0 ∈ Set.Ici (0 : ℝ) ∧
      x0 * y + x0 ^ p / p = -((-y) ^ (p / (p - 1))) / (p / (p - 1)) := by
  first
  | exact _root_.negativeRpowCriticalPoint_mem_and_eval
  | exact _root_.negativeRpowCriticalPoint_mem_and_eval (p := p) (y := y) (hp0 := hp0) (hp1 := hp1) (hy := hy)
  | solve | apply _root_.negativeRpowCriticalPoint_mem_and_eval <;> assumption
  | solve | symm; apply _root_.negativeRpowCriticalPoint_mem_and_eval <;> assumption

#print axioms recovered_6

lemma recovered_7
    (p y x : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hy : y < 0) (hx : x ∈ Set.Ici (0 : ℝ)) :
    x * y + x ^ p / p ≤ -((-y) ^ (p / (p - 1))) / (p / (p - 1)) := by
  first
  | exact _root_.negativeRpowObjective_le_criticalValue_of_neg
  | exact _root_.negativeRpowObjective_le_criticalValue_of_neg (p := p) (y := y) (x := x) (hp0 := hp0) (hp1 := hp1) (hy := hy) (hx := hx)
  | solve | apply _root_.negativeRpowObjective_le_criticalValue_of_neg <;> assumption
  | solve | symm; apply _root_.negativeRpowObjective_le_criticalValue_of_neg <;> assumption

#print axioms recovered_7

theorem recovered_8
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (y : ℝ) :
    (negative_rpow_extension p)∗ y =
      if y < 0 then ((-((-y) ^ (p / (p - 1))) / (p / (p - 1)) : ℝ) : EReal) else ⊤ := by
  first
  | exact _root_.negative_rpow_extension_conjugate_eq
  | exact _root_.negative_rpow_extension_conjugate_eq (p := p) (hp0 := hp0) (hp1 := hp1) (y := y)
  | solve | apply _root_.negative_rpow_extension_conjugate_eq <;> assumption
  | solve | symm; apply _root_.negative_rpow_extension_conjugate_eq <;> assumption

#print axioms recovered_8


end


end Recovery_F_fa1bf5a4dd7fa2211805e8cb
