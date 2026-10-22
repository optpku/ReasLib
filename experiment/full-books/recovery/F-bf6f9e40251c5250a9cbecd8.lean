import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_10
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_9
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Lemma_3_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_12
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import Mathlib.Analysis.Calculus.Rademacher
import ReasLib.Analysis.Convex.DirectionalDerivative
import ReasLib.Analysis.Convex.SubdifferentialGradient
import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bf6f9e40251c5250a9cbecd8

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name









                                                                               

open InnerProductSpace (toDual)
open Filter
open scoped Topology Gradient

universe u

noncomputable section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                             
                                                                                              
                                                                                            
                                                                                             
                                                                                        
                                                                                                   
                                                                                             
                                                                         
recall effective_domain
recall finite_domain
recall is_convex_function
recall is_differentiable_at
recall strongDualSubdifferential
recall subdifferential_nonempty_at_interior_point
recall properExtendedRealFunctionOfConvexInteriorFiniteDomain
recall directional_derivative_isGreatest_subgradient_pairings_at_interior_point
recall exists_subgradient_pairing_eq_directional_derivative_at_interior_point
recall directional_derivative_eq_of_mem_interior_of_hasFDerivAt
recall exists_closedBall_lipschitzOnWith_toReal_of_mem_interior
recall tendstoRealDirectionalQuotientOfHasDirectionalDerivativeAt

                                                                                       
                                        

  private lemma recovered_0
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    Set.Nonempty (∂ₛf(x)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13.0.strongDualSubdifferential_nonempty_at_interiorFiniteDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13.0.strongDualSubdifferential_nonempty_at_interiorFiniteDomain") (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13.0.strongDualSubdifferential_nonempty_at_interiorFiniteDomain") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13.0.strongDualSubdifferential_nonempty_at_interiorFiniteDomain") <;> assumption

#print axioms recovered_0

private lemma recovered_1
    (f : E → EReal) (x : E) (hconvex : is_convex_function f) (hdiff : is_differentiable_at f x)
    {g : StrongDual ℝ E} (hg : g ∈ ∂ₛf(x)) :
    g = toDual ℝ E (∇ (fun y ↦ (f y).toReal) x) := by
  first
  | exact _root_.eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt
  | exact _root_.eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt (f := f) (x := x) (hconvex := hconvex) (hdiff := hdiff) (g := g) (hg := hg)
  | solve | apply _root_.eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt <;> assumption
  | solve | symm; apply _root_.eq_toDualGradient_of_memStrongDualSubdifferential_of_isDifferentiableAt <;> assumption

#print axioms recovered_1

private lemma recovered_2
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) (hunique : (∂ₛf(x)).Subsingleton) :
    ∃ g ∈ ∂ₛf(x), ∀ d : E, directional_derivative f x d = (g d : EReal) := by
  first
  | exact _root_.exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton
  | exact _root_.exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton (f := f) (x := x) (hconvex := hconvex) (hx := hx) (hunique := hunique)
  | solve | apply _root_.exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton <;> assumption
  | solve | symm; apply _root_.exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton <;> assumption

#print axioms recovered_2
omit [FiniteDimensional ℝ E] in
                                                                                         
                                                                      

private lemma recovered_3
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) {g : StrongDual ℝ E}
    (hdir : ∀ d : E, directional_derivative f x d = (g d : EReal)) (v : E) :
    HasLineDerivAt ℝ (fun y ↦ (f y).toReal) (g v) x v := by
  first
  | exact _root_.hasLineDerivAt_toReal_of_directionalDerivativeEq_apply
  | exact _root_.hasLineDerivAt_toReal_of_directionalDerivativeEq_apply (f := f) (x := x) (hconvex := hconvex) (hx := hx) (g := g) (hdir := hdir) (v := v)
  | solve | apply _root_.hasLineDerivAt_toReal_of_directionalDerivativeEq_apply <;> assumption
  | solve | symm; apply _root_.hasLineDerivAt_toReal_of_directionalDerivativeEq_apply <;> assumption

#print axioms recovered_3

private lemma recovered_4
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) {g : StrongDual ℝ E}
    (hdir : ∀ d : E, directional_derivative f x d = (g d : EReal)) :
    HasFDerivAt (fun y ↦ (f y).toReal) g x := by
  first
  | exact _root_.hasFDerivAt_toReal_of_directionalDerivativeEq_apply
  | exact _root_.hasFDerivAt_toReal_of_directionalDerivativeEq_apply (f := f) (x := x) (hconvex := hconvex) (hx := hx) (g := g) (hdir := hdir)
  | solve | apply _root_.hasFDerivAt_toReal_of_directionalDerivativeEq_apply <;> assumption
  | solve | symm; apply _root_.hasFDerivAt_toReal_of_directionalDerivativeEq_apply <;> assumption

#print axioms recovered_4

theorem recovered_5
    (f : E → EReal) (x : E) (hconvex : is_convex_function f) (hdiff : is_differentiable_at f x) :
    ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)} := by
  first
  | exact _root_.subdifferential_eq_singleton_gradient_of_differentiableAt
  | exact _root_.subdifferential_eq_singleton_gradient_of_differentiableAt (f := f) (x := x) (hconvex := hconvex) (hdiff := hdiff)
  | solve | apply _root_.subdifferential_eq_singleton_gradient_of_differentiableAt <;> assumption
  | solve | symm; apply _root_.subdifferential_eq_singleton_gradient_of_differentiableAt <;> assumption

#print axioms recovered_5

theorem recovered_6
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f))
    (hunique : (∂ₛf(x)).Subsingleton) :
    is_differentiable_at f x ∧ ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)} := by
  first
  | exact _root_.StrongDualSubdifferential.differentiableAt_and_eq_singleton
  | exact _root_.StrongDualSubdifferential.differentiableAt_and_eq_singleton (f := f) (x := x) (hconvex := hconvex) (hx := hx) (hunique := hunique)
  | solve | apply _root_.StrongDualSubdifferential.differentiableAt_and_eq_singleton <;> assumption
  | solve | symm; apply _root_.StrongDualSubdifferential.differentiableAt_and_eq_singleton <;> assumption

#print axioms recovered_6

theorem recovered_7
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    (∂ₛf(x)).Subsingleton ↔ is_differentiable_at f x := by
  first
  | exact _root_.strongDualSubdifferential_subsingleton_iff_is_differentiable_at
  | exact _root_.strongDualSubdifferential_subsingleton_iff_is_differentiable_at (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.strongDualSubdifferential_subsingleton_iff_is_differentiable_at <;> assumption
  | solve | symm; apply _root_.strongDualSubdifferential_subsingleton_iff_is_differentiable_at <;> assumption

#print axioms recovered_7

theorem recovered_8
    (f : E → EReal) (x : E) (hconvex : is_convex_function f)
    (hx : x ∈ interior (finite_domain f)) :
    ∂ₛf(x) = {toDual ℝ E (∇ (fun y ↦ (f y).toReal) x)} ↔
      is_differentiable_at f x := by
  first
  | exact _root_.subdifferential_eq_singleton_gradient_iff_is_differentiable_at
  | exact _root_.subdifferential_eq_singleton_gradient_iff_is_differentiable_at (f := f) (x := x) (hconvex := hconvex) (hx := hx)
  | solve | apply _root_.subdifferential_eq_singleton_gradient_iff_is_differentiable_at <;> assumption
  | solve | symm; apply _root_.subdifferential_eq_singleton_gradient_iff_is_differentiable_at <;> assumption

#print axioms recovered_8


end


end Recovery_F_bf6f9e40251c5250a9cbecd8
