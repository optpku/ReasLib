import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import ReasLib.Analysis.Convex.EuclideanSubdifferential
import ReasLib.Analysis.Convex.StrongDualSubdifferential
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_609612e788974286bf7e899c

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



                                                                               

universe u

section

open Bornology

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                                
                                                                                                
                                                                                                  
                                                  
                                                              
                                                                         
recall subdifferential
recall convex_subdifferential

                                                                                            
                                                                                                 

abbrev recovered_0 (f : E → EReal) (x : E) : Set (StrongDual ℝ E) :=
  ((↑) : StrongDual ℝ E → Module.Dual ℝ E) ⁻¹' ∂ f(x)


example : @recovered_0 = (by first | exact @_root_.strongDualSubdifferential | (apply _root_.strongDualSubdifferential <;> assumption) | (intros; apply _root_.strongDualSubdifferential <;> assumption)) := rfl
#print axioms recovered_0

                                                                                          
                                                                         

@[simp] theorem recovered_1
    {f : E → EReal} {x : E} {g : StrongDual ℝ E} :
    g ∈ ∂ₛ f(x) ↔ (g : Module.Dual ℝ E) ∈ ∂ f(x) := by
  first
  | exact _root_.mem_strongDualSubdifferential
  | exact _root_.mem_strongDualSubdifferential (f := f) (x := x) (g := g)
  | solve | apply _root_.mem_strongDualSubdifferential <;> assumption
  | solve | symm; apply _root_.mem_strongDualSubdifferential <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (f : E → EReal) (x y : E) :
    IsClosed {g : StrongDual ℝ E | f x + (((g (y - x) : ℝ) : EReal)) ≤ f y} := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.isClosed_subgradientSupportHalfspace")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.isClosed_subgradientSupportHalfspace") (f := f) (x := x) (y := y)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.isClosed_subgradientSupportHalfspace") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.isClosed_subgradientSupportHalfspace") <;> assumption

#print axioms recovered_2

private lemma recovered_3
    (f : E → EReal) (x : E) (hx : x ∈ effective_domain f) :
    ∂ₛ f(x) = ⋂ y : E, {g : StrongDual ℝ E | f x + (((g (y - x) : ℝ) : EReal)) ≤ f y} := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_eq_iInter_supportHalfspaces")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_eq_iInter_supportHalfspaces") (f := f) (x := x) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_eq_iInter_supportHalfspaces") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_eq_iInter_supportHalfspaces") <;> assumption

#print axioms recovered_3

private lemma recovered_4
    (f : E → EReal) (x : E) :
    ∂ₛ f(x) =
      (ContinuousLinearMap.coeLM ℝ : StrongDual ℝ E →ₗ[ℝ] Module.Dual ℝ E) ⁻¹' ∂ f(x) := by
  first
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_linearPreimage")
  | exact (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_linearPreimage") (f := f) (x := x)
  | solve | apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_linearPreimage") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.ReasLib.Analysis.Convex.StrongDualSubdifferential.0.strongDualSubdifferential_linearPreimage") <;> assumption

#print axioms recovered_4

theorem recovered_5 (f : E → EReal) (x : E) :
    IsClosed (∂ₛ f(x)) := by
  first
  | exact _root_.isClosed_subdifferential
  | exact _root_.isClosed_subdifferential (f := f) (x := x)
  | solve | apply _root_.isClosed_subdifferential <;> assumption
  | solve | symm; apply _root_.isClosed_subdifferential <;> assumption

#print axioms recovered_5

theorem recovered_6 (f : E → EReal) (x : E) :
    Convex ℝ (∂ₛ f(x)) := by
  first
  | exact _root_.convex_strongDualSubdifferential
  | exact _root_.convex_strongDualSubdifferential (f := f) (x := x)
  | solve | apply _root_.convex_strongDualSubdifferential <;> assumption
  | solve | symm; apply _root_.convex_strongDualSubdifferential <;> assumption

#print axioms recovered_6
end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                              
                                                                          
                                     

theorem recovered_7
    (f : E → EReal) (x : E) :
    ∂ₛ f(x) =
      (LinearMap.toContinuousLinearMap : (Module.Dual ℝ E) ≃ₗ[ℝ] StrongDual ℝ E) ''
        ∂ f(x) := by
  first
  | exact _root_.strongDualSubdifferential_eq_image_subdifferential
  | exact _root_.strongDualSubdifferential_eq_image_subdifferential (f := f) (x := x)
  | solve | apply _root_.strongDualSubdifferential_eq_image_subdifferential <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_eq_image_subdifferential <;> assumption

#print axioms recovered_7
end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                                                 
                                                                                                
                                                                           

abbrev recovered_8 (f : E → EReal) (x : E) : Set E :=
  (toDualMap ℝ E) ⁻¹' strongDualSubdifferential f x

                                                                                                  
                                                       

example : @recovered_8 = (by first | exact @_root_.euclideanSubdifferential | (apply _root_.euclideanSubdifferential <;> assumption) | (intros; apply _root_.euclideanSubdifferential <;> assumption)) := rfl
#print axioms recovered_8

@[simp] theorem recovered_9
    {f : E → EReal} {x z : E} :
    z ∈ euclideanSubdifferential f x ↔
      toDualMap ℝ E z ∈ strongDualSubdifferential f x := by
  first
  | exact _root_.mem_euclideanSubdifferential_iff
  | exact _root_.mem_euclideanSubdifferential_iff (f := f) (x := x) (z := z)
  | solve | apply _root_.mem_euclideanSubdifferential_iff <;> assumption
  | solve | symm; apply _root_.mem_euclideanSubdifferential_iff <;> assumption

#print axioms recovered_9
end



end Recovery_F_609612e788974286bf7e899c
