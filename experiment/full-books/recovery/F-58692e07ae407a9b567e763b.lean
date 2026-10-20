import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_11
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import ReasLib.Analysis.Optimization.Lagrangian
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_58692e07ae407a9b567e763b




                                                                               

universe u

noncomputable section

open InnerProductSpace (toDualMap)
open Matrix

section

variable {E : Type u} {m : ℕ}

local notation "Λ" => EuclideanSpace ℝ (Fin m)

                                                                                                 
                                                                       
                                                                                             
                                                

def recovered_0 (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ) : EReal :=
  if _ : ∀ i : Fin m, 0 ≤ lam i then
    sInf ((fun x : E ↦ ((f x + dotProduct lam (g x) : ℝ) : EReal)) '' X)
  else
    ⊥

                                                                                               
                                                 
                                                                                             
                                     

example : @recovered_0 = (by first | exact @_root_.dualFunction | (apply _root_.dualFunction <;> assumption) | (intros; apply _root_.dualFunction <;> assumption)) := rfl
#print axioms recovered_0
abbrev dualFunction (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ) : EReal :=
  if _ : ∀ i : Fin m, 0 ≤ lam i then
    sInf ((fun x : E ↦ ((f x + dotProduct lam (g x) : ℝ) : EReal)) '' X)
  else
    ⊥

                                                                                               
                                                 
                                                                                             
                                     

theorem recovered_1
    (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    dualFunction X f g lam =
      sInf ((fun x : E ↦ ((f x + dotProduct lam (g x) : ℝ) : EReal)) '' X) := by
  first
  | exact _root_.dualFunction_eq_sInf_of_nonneg
  | exact _root_.dualFunction_eq_sInf_of_nonneg (X := X) (f := f) (g := g) (lam := lam) (hlam := hlam)
  | solve | apply _root_.dualFunction_eq_sInf_of_nonneg <;> assumption
  | solve | symm; apply _root_.dualFunction_eq_sInf_of_nonneg <;> assumption

#print axioms recovered_1
alias «dualFunction_eq_sInf_of_nonneg» := recovered_1

@[simp] theorem recovered_2
    (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ)
    (hlam : ¬ ∀ i : Fin m, 0 ≤ lam i) :
    dualFunction X f g lam = ⊥ := by
  first
  | exact _root_.dualFunction_eq_bot_of_not_nonneg
  | exact _root_.dualFunction_eq_bot_of_not_nonneg (X := X) (f := f) (g := g) (lam := lam) (hlam := hlam)
  | solve | apply _root_.dualFunction_eq_bot_of_not_nonneg <;> assumption
  | solve | symm; apply _root_.dualFunction_eq_bot_of_not_nonneg <;> assumption

#print axioms recovered_2
alias «dualFunction_eq_bot_of_not_nonneg» := recovered_2

lemma recovered_3
    (X : Set E) (f : E → ℝ) (g : E → Λ) (mu : Λ)
    (hmu : mu ∈ effective_domain (fun ν ↦ -dualFunction X f g ν)) :
    ∀ i : Fin m, 0 ≤ mu i := by
  first
  | exact _root_.mem_effective_domain_neg_dualFunction_imp_nonneg
  | exact _root_.mem_effective_domain_neg_dualFunction_imp_nonneg (X := X) (f := f) (g := g) (mu := mu) (hmu := hmu)
  | solve | apply _root_.mem_effective_domain_neg_dualFunction_imp_nonneg <;> assumption
  | solve | symm; apply _root_.mem_effective_domain_neg_dualFunction_imp_nonneg <;> assumption

#print axioms recovered_3
alias «mem_effective_domain_neg_dualFunction_imp_nonneg» := recovered_3

lemma recovered_4
    (X : Set E) (f : E → ℝ) (g : E → Λ) (mu : Λ) {x : E}
    (hx : x ∈ X) (hmu : ∀ i : Fin m, 0 ≤ mu i) :
    dualFunction X f g mu ≤ ((f x + dotProduct mu (g x) : ℝ) : EReal) := by
  first
  | exact _root_.dualFunction_le_lagrangian_value_of_nonneg
  | exact _root_.dualFunction_le_lagrangian_value_of_nonneg (X := X) (f := f) (g := g) (mu := mu) (x := x) (hx := hx) (hmu := hmu)
  | solve | apply _root_.dualFunction_le_lagrangian_value_of_nonneg <;> assumption
  | solve | symm; apply _root_.dualFunction_le_lagrangian_value_of_nonneg <;> assumption

#print axioms recovered_4
alias «dualFunction_le_lagrangian_value_of_nonneg» := recovered_4

private lemma recovered_5
    (u v : Λ) :
    ((toDualMap ℝ Λ v) u : ℝ) = dotProduct u v := by
                                                                                             
  simpa [InnerProductSpace.toDualMap_apply_apply, dotProduct, mul_comm] using
    (EuclideanSpace.inner_toLp_toLp v.ofLp u.ofLp)
#print axioms recovered_5
alias «toDualMap_apply_eq_dotProduct» := recovered_5

theorem recovered_6
    (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ) (xLambda : E)
    (hxLambda : xLambda ∈ X)
    (hattained :
      dualFunction X f g lam =
        ((f xLambda + dotProduct lam (g xLambda) : ℝ) : EReal)) :
    toDualMap ℝ Λ (-(g xLambda)) ∈
      strongDualSubdifferential (fun μ ↦ -dualFunction X f g μ) lam := by
  first
  | exact _root_.mem_strongDualSubdifferential_neg_dualFunction
  | exact _root_.mem_strongDualSubdifferential_neg_dualFunction (X := X) (f := f) (g := g) (lam := lam) (xLambda := xLambda) (hxLambda := hxLambda) (hattained := hattained)
  | solve | apply _root_.mem_strongDualSubdifferential_neg_dualFunction <;> assumption
  | solve | symm; apply _root_.mem_strongDualSubdifferential_neg_dualFunction <;> assumption

#print axioms recovered_6
alias «neg_constraint_vector_mem_strongDualSubdifferential_neg_dualFunction_of_attained» := recovered_6
end


end


end Recovery_F_58692e07ae407a9b567e763b
