import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_14
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_21
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_9
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_4090fb6c090e0a970bccee00

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





                                                                               

noncomputable section

universe u

open scoped Gradient

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (f : E → ℝ) (g : E → EReal)
variable [IsProperExtendedRealFunction g] [Fact (LowerSemicontinuous g)]
  [Fact (is_convex_function g)]

                                                                                  

                
                                                                                       
                                                               
                                                                                          
                                                                                              
                                                                                          
                                                                             
                                                                                                 
                                                                                     
                                                                                              
                                                                                    

                                                                                               
                                                                                                 
                                                              

                                          
                                                                
                                 

def recovered_0 (Lf σ : PosReal) : ℝ :=
  let κ := κ(PosReal.toNNReal Lf, σ)
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

                                                                                                  
                                                                  
                                                               
                                         

example : @recovered_0 = (by first | exact @_root_.vfista_momentum | (apply _root_.vfista_momentum <;> assumption) | (intros; apply _root_.vfista_momentum <;> assumption)) := rfl
#print axioms recovered_0
abbrev vfista_momentum (Lf σ : PosReal) : ℝ :=
  let κ := κ(PosReal.toNNReal Lf, σ)
  (Real.sqrt κ - 1) / (Real.sqrt κ + 1)

                                                                                                  
                                                                  
                                                               
                                         

@[simp] theorem recovered_1 (Lf σ : PosReal) :
    vfista_momentum Lf σ =
      (Real.sqrt ((Lf : ℝ) / (σ : ℝ)) - 1) /
        (Real.sqrt ((Lf : ℝ) / (σ : ℝ)) + 1) := by
  first
  | exact _root_.vfista_momentum_eq
  | exact _root_.vfista_momentum_eq (Lf := Lf) (σ := σ)
  | solve | apply _root_.vfista_momentum_eq <;> assumption
  | solve | symm; apply _root_.vfista_momentum_eq <;> assumption

#print axioms recovered_1
alias «vfista_momentum_eq» := recovered_1

private def recovered_2
    (x0 : E) (Lf σ : PosReal) :
    ℕ → E × E
  | 0 => (x0, x0)
  | k + 1 =>
      let (xk, yk) := (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_14.0.vfista_state") f g x0 Lf σ k
      let xNext := T[Lf; f, g] yk
      let β := vfista_momentum Lf σ
      (xNext, xNext + β • (xNext - xk))

                                                                                    
                                                                                                
                                                                                           

example : @recovered_2 = (by first | exact @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_14.0.vfista_state") | (apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_14.0.vfista_state") <;> assumption) | (intros; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_14.0.vfista_state") <;> assumption)) := by
  funext E instNorm instInner instProper f g hgProper hgClosed hgConvex x0 Lf sigma k
  cases k <;> rfl
#print axioms recovered_2
noncomputable abbrev vfista_state := @(recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_14.0.vfista_state")

def recovered_3
    (x0 : E) (Lf σ : PosReal) (k : ℕ) : E :=
  (vfista_state f g x0 Lf σ k).1

                                            

example : @recovered_3 = (by first | exact @_root_.vfista_x | (apply _root_.vfista_x <;> assumption) | (intros; apply _root_.vfista_x <;> assumption)) := rfl
#print axioms recovered_3
abbrev vfista_x
    (x0 : E) (Lf σ : PosReal) (k : ℕ) : E :=
  (vfista_state f g x0 Lf σ k).1

                                            

def recovered_4
    (x0 : E) (Lf σ : PosReal) (k : ℕ) : E :=
  (vfista_state f g x0 Lf σ k).2

                                                                                                 
                       
                                                               

example : @recovered_4 = (by first | exact @_root_.vfista_y | (apply _root_.vfista_y <;> assumption) | (intros; apply _root_.vfista_y <;> assumption)) := rfl
#print axioms recovered_4
abbrev vfista_y
    (x0 : E) (Lf σ : PosReal) (k : ℕ) : E :=
  (vfista_state f g x0 Lf σ k).2

                                                                                                 
                       
                                                               

@[simp] theorem recovered_5
    (x0 : E) (Lf σ : PosReal) :
    vfista_x f g x0 Lf σ 0 = x0 := by
  first
  | exact _root_.vfista_x_zero
  | exact _root_.vfista_x_zero (x0 := x0) (Lf := Lf) (σ := σ)
  | solve | apply _root_.vfista_x_zero <;> assumption
  | solve | symm; apply _root_.vfista_x_zero <;> assumption

#print axioms recovered_5
alias «vfista_x_zero» := recovered_5

@[simp] theorem recovered_6
    (x0 : E) (Lf σ : PosReal) :
    vfista_y f g x0 Lf σ 0 = x0 := by
  first
  | exact _root_.vfista_y_zero
  | exact _root_.vfista_y_zero (x0 := x0) (Lf := Lf) (σ := σ)
  | solve | apply _root_.vfista_y_zero <;> assumption
  | solve | symm; apply _root_.vfista_y_zero <;> assumption

#print axioms recovered_6
alias «vfista_y_zero» := recovered_6

theorem recovered_7
    (x0 : E) (Lf σ : PosReal) (k : ℕ) :
    vfista_x f g x0 Lf σ (k + 1) =
      T[Lf; f, g] (vfista_y f g x0 Lf σ k) := by
  first
  | exact _root_.vfista_x_succ
  | exact _root_.vfista_x_succ (x0 := x0) (Lf := Lf) (σ := σ) (k := k)
  | solve | apply _root_.vfista_x_succ <;> assumption
  | solve | symm; apply _root_.vfista_x_succ <;> assumption

#print axioms recovered_7
alias «vfista_x_succ» := recovered_7

theorem recovered_8
    (x0 : E) (Lf σ : PosReal) (k : ℕ) :
    vfista_y f g x0 Lf σ (k + 1) =
      vfista_x f g x0 Lf σ (k + 1) +
        vfista_momentum Lf σ •
          (vfista_x f g x0 Lf σ (k + 1) - vfista_x f g x0 Lf σ k) := by
  first
  | exact _root_.vfista_y_succ
  | exact _root_.vfista_y_succ (x0 := x0) (Lf := Lf) (σ := σ) (k := k)
  | solve | apply _root_.vfista_y_succ <;> assumption
  | solve | symm; apply _root_.vfista_y_succ <;> assumption

#print axioms recovered_8
alias «vfista_y_succ» := recovered_8
end


end


end Recovery_F_4090fb6c090e0a970bccee00
