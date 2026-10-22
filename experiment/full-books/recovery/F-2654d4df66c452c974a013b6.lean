import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_3
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_12
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_24
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_25
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_45
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Example_10_44
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_5
import ReasLib.Analysis.Calculus.LSmooth
import ReasLib.Analysis.Convex.Conjugate.Smooth
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2654d4df66c452c974a013b6



















                                                                               

universe u v

noncomputable section

open InnerProductSpace (toDualMap)

                                                                                               
                                                                                                   
                                                                                                 
                                                                                                   
                                                                                                  
                                                                                      

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

                                                                                                
                                             

@[simp] theorem recovered_0
    (f : E → EReal) (A : E →ₗ[ℝ] Y) (y : Y) :
    dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ Y y) =
      (f∗) (A.adjoint y) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_apply
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_apply (f := f) (A := A) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_dual_F_primal_apply <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_F_primal_apply <;> assumption

#print axioms recovered_0

theorem recovered_1
    (f : E → EReal) (A : E →ₗ[ℝ] Y) :
    is_convex_function (fun y : Y ↦ (f∗) (A.adjoint y)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_convex
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_convex (f := f) (A := A)
  | solve | apply _root_.dual_based_proximal_gradient_dual_F_primal_convex <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_F_primal_convex <;> assumption

#print axioms recovered_1

theorem recovered_2
    (σ : PosReal) (f : E → EReal) (A : E →ₗ[ℝ] Y)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)) :
    ∀ y : Y,
      (f∗) (A.adjoint y) ≠ ⊥ ∧
        (f∗) (A.adjoint y) < ⊤ := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_finite_valued
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_finite_valued (σ := σ) (f := f) (A := A) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_strong := hf_strong)
  | solve | apply _root_.dual_based_proximal_gradient_dual_F_primal_finite_valued <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_F_primal_finite_valued <;> assumption

#print axioms recovered_2

lemma recovered_3
    (f : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ z : E, (f∗) z ≠ ⊥ ∧ (f∗) z < ⊤)
    {x g : E}
    (hx : x ∈ euclideanSubdifferentialAt (fun y : E ↦ ((f∗) y).toReal) g) :
    (toDualMap ℝ E g : Module.Dual ℝ E) ∈ ∂ f(x) := by
  first
  | exact _root_.mem_subdifferential_of_memEuclideanSubdifferentialAt_primalConjugate
  | exact _root_.mem_subdifferential_of_memEuclideanSubdifferentialAt_primalConjugate (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hfinite := hfinite) (x := x) (g := g) (hx := hx)
  | solve | apply _root_.mem_subdifferential_of_memEuclideanSubdifferentialAt_primalConjugate <;> assumption
  | solve | symm; apply _root_.mem_subdifferential_of_memEuclideanSubdifferentialAt_primalConjugate <;> assumption

#print axioms recovered_3

theorem recovered_4
    (σ : PosReal) (f : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)) :
    is_l_smooth_on
      (fun x : E ↦ ((f∗) x).toReal)
      Set.univ
      (Real.toNNReal (1 / (σ : ℝ))) := by
  first
  | exact _root_.conjugate_function_primal_is_l_smooth_on_of_proper_closed_strongConvexOn
  | exact _root_.conjugate_function_primal_is_l_smooth_on_of_proper_closed_strongConvexOn (σ := σ) (f := f) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_strong := hf_strong)
  | solve | apply _root_.conjugate_function_primal_is_l_smooth_on_of_proper_closed_strongConvexOn <;> assumption
  | solve | symm; apply _root_.conjugate_function_primal_is_l_smooth_on_of_proper_closed_strongConvexOn <;> assumption

#print axioms recovered_4

theorem recovered_5
    (σ : PosReal) (f : E → EReal) (A : E →ₗ[ℝ] Y)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_strong : StrongConvexOn (effective_domain f) (σ : ℝ) (fun x ↦ (f x).toReal)) :
    is_l_smooth_on
      (fun y : Y ↦ ((f∗) (A.adjoint y)).toReal)
      Set.univ
      (Real.toNNReal (1 / (σ : ℝ)) * ‖A.toContinuousLinearMap‖₊ ^ (2 : ℕ)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_is_l_smooth
  | exact _root_.dual_based_proximal_gradient_dual_F_primal_is_l_smooth (σ := σ) (f := f) (A := A) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_strong := hf_strong)
  | solve | apply _root_.dual_based_proximal_gradient_dual_F_primal_is_l_smooth <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_F_primal_is_l_smooth <;> assumption

#print axioms recovered_5

theorem recovered_6
    (σ : PosReal) (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (_h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    is_convex_function (fun y : Y ↦ (f∗) (A.adjoint y)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_F_convex_of_problem
  | exact _root_.dual_based_proximal_gradient_dual_F_convex_of_problem (σ := σ) (f := f) (g := g) (A := A) (_h_problem := _h_problem)
  | solve | apply _root_.dual_based_proximal_gradient_dual_F_convex_of_problem <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_F_convex_of_problem <;> assumption

#print axioms recovered_6

theorem recovered_7
    (σ : PosReal) (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    is_l_smooth_on
      (fun y : Y ↦ ((f∗) (A.adjoint y)).toReal)
      Set.univ
      (Real.toNNReal (1 / (σ : ℝ)) * ‖A.toContinuousLinearMap‖₊ ^ (2 : ℕ)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_F_is_l_smooth_of_problem
  | exact _root_.dual_based_proximal_gradient_dual_F_is_l_smooth_of_problem (σ := σ) (f := f) (g := g) (A := A) (h_problem := h_problem)
  | solve | apply _root_.dual_based_proximal_gradient_dual_F_is_l_smooth_of_problem <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_F_is_l_smooth_of_problem <;> assumption

#print axioms recovered_7
end

section

variable {Y : Type v}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

                                                                                              
                                    

@[simp] theorem recovered_8
    (g : Y → EReal) (y : Y) :
    dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ Y y) = (g∗) (-y) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_G_primal_apply
  | exact _root_.dual_based_proximal_gradient_dual_G_primal_apply (g := g) (y := y)
  | solve | apply _root_.dual_based_proximal_gradient_dual_G_primal_apply <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_G_primal_apply <;> assumption

#print axioms recovered_8

theorem recovered_9
    [FiniteDimensional ℝ Y]
    (g : Y → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) :
    IsProperExtendedRealFunction (fun y : Y ↦ (g∗) (-y)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_G_primal_proper
  | exact _root_.dual_based_proximal_gradient_dual_G_primal_proper (g := g) (hg_proper := hg_proper) (hg_convex := hg_convex)
  | solve | apply _root_.dual_based_proximal_gradient_dual_G_primal_proper <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_G_primal_proper <;> assumption

#print axioms recovered_9

theorem recovered_10
    (g : Y → EReal) :
    LowerSemicontinuous (fun y : Y ↦ (g∗) (-y)) ∧
      is_convex_function (fun y : Y ↦ (g∗) (-y)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_G_primal_closed_and_convex
  | exact _root_.dual_based_proximal_gradient_dual_G_primal_closed_and_convex (g := g)
  | solve | apply _root_.dual_based_proximal_gradient_dual_G_primal_closed_and_convex <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_G_primal_closed_and_convex <;> assumption

#print axioms recovered_10
end

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

                                                                                    
                             

theorem recovered_11
    [FiniteDimensional ℝ Y]
    (σ : PosReal) (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    IsProperExtendedRealFunction (fun y : Y ↦ (g∗) (-y)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_G_proper_of_problem
  | exact _root_.dual_based_proximal_gradient_dual_G_proper_of_problem (σ := σ) (f := f) (g := g) (A := A) (h_problem := h_problem)
  | solve | apply _root_.dual_based_proximal_gradient_dual_G_proper_of_problem <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_G_proper_of_problem <;> assumption

#print axioms recovered_11

theorem recovered_12
    (σ : PosReal) (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (_h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    LowerSemicontinuous (fun y : Y ↦ (g∗) (-y)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_G_closed_of_problem
  | exact _root_.dual_based_proximal_gradient_dual_G_closed_of_problem (σ := σ) (f := f) (g := g) (A := A) (_h_problem := _h_problem)
  | solve | apply _root_.dual_based_proximal_gradient_dual_G_closed_of_problem <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_G_closed_of_problem <;> assumption

#print axioms recovered_12

theorem recovered_13
    (σ : PosReal) (f : E → EReal) (g : Y → EReal) (A : E →ₗ[ℝ] Y)
    (_h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    is_convex_function (fun y : Y ↦ (g∗) (-y)) := by
  first
  | exact _root_.dual_based_proximal_gradient_dual_G_convex_of_problem
  | exact _root_.dual_based_proximal_gradient_dual_G_convex_of_problem (σ := σ) (f := f) (g := g) (A := A) (_h_problem := _h_problem)
  | solve | apply _root_.dual_based_proximal_gradient_dual_G_convex_of_problem <;> assumption
  | solve | symm; apply _root_.dual_based_proximal_gradient_dual_G_convex_of_problem <;> assumption

#print axioms recovered_13
end


end


end Recovery_F_2654d4df66c452c974a013b6
