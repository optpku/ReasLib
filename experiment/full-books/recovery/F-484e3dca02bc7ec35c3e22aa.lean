import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_12
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_3
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_15
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_7
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_11
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_12
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_6
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_10
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_15
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_67
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_2
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_2
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_5
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_484e3dca02bc7ec35c3e22aa

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name




























                                                                               

noncomputable section

universe u v

open scoped Gradient
open InnerProductSpace (toDualMap)

section

variable {E : Type u} {V : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V)

local notation "F" => fun z : V ↦ dual_based_proximal_gradient_dual_F_term f A (toDualMap ℝ V z)
local notation "G" => fun z : V ↦ dual_based_proximal_gradient_dual_G_term g (toDualMap ℝ V z)
local notation "pOpt" => dual_based_proximal_gradient_primal_optimal_value f g A
local notation "q" => dual_based_proximal_gradient_lagrange_dual_objective_primal f g A
local notation "qOpt" => dual_based_proximal_gradient_lagrange_dual_problem_value f g A

                                                                                   

                                         
                                                                                                
                                                                
                                                                                                
                                                                                     
                                          
                                                                                               
                               
                                                                                             
                                

                                                                                                
                                                                                              
                                             

                                                                                         
                                                  

lemma recovered_0
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {yBar : V} {xBar : E}
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    Module.Dual.eval ℝ E xBar ∈
      subdifferential
        (conjugate_function f)
        (InnerProductSpace.toDualMap ℝ E (A.adjoint yBar)) := by
  first
  | exact _root_.evalMemConjugateSubdifferential_of_memDualPrimalArgmax
  | exact _root_.evalMemConjugateSubdifferential_of_memDualPrimalArgmax (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.evalMemConjugateSubdifferential_of_memDualPrimalArgmax <;> assumption
  | solve | symm; apply _root_.evalMemConjugateSubdifferential_of_memDualPrimalArgmax <;> assumption

#print axioms recovered_0

lemma recovered_1
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {yBar : V} {xBar : E}
    (hx :
      Module.Dual.eval ℝ E xBar ∈
        subdifferential (conjugate_function f) (InnerProductSpace.toDualMap ℝ E (A.adjoint yBar))) :
    xBar = ∇ (fun z : E ↦ ((f∗) z).toReal) (A.adjoint yBar) := by
  first
  | exact _root_.conjugateSubgradientEval_eqGradientPoint
  | exact _root_.conjugateSubgradientEval_eqGradientPoint (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (hx := hx)
  | solve | apply _root_.conjugateSubgradientEval_eqGradientPoint <;> assumption
  | solve | symm; apply _root_.conjugateSubgradientEval_eqGradientPoint <;> assumption

#print axioms recovered_1

lemma recovered_2
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    {yBar : V} {xBar : E}
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    xBar = ∇ (fun z : E ↦ ((f∗) z).toReal) (A.adjoint yBar) := by
  first
  | exact _root_.dualPrimalArgmax_eqConjugateGradient
  | exact _root_.dualPrimalArgmax_eqConjugateGradient (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.dualPrimalArgmax_eqConjugateGradient <;> assumption
  | solve | symm; apply _root_.dualPrimalArgmax_eqConjugateGradient <;> assumption

#print axioms recovered_2

lemma recovered_3
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (v : V) :
    ∇ (fun z : V ↦ (((f∗) (A.adjoint z)).toReal)) v =
      A (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v)) := by
  first
  | exact _root_.gradientConjugatePullback_eq
  | exact _root_.gradientConjugatePullback_eq (σ := σ) (h_problem := h_problem) (v := v)
  | solve | apply _root_.gradientConjugatePullback_eq <;> assumption
  | solve | symm; apply _root_.gradientConjugatePullback_eq <;> assumption

#print axioms recovered_3

def recovered_4 (L : PosReal) : V → EReal :=
  (((1 / L : PosReal) : EReal) • (g∗))

                                                                                            

example : @recovered_4 = (by first | exact @_root_.scaledDualConjugate | (apply _root_.scaledDualConjugate <;> assumption) | (intros; apply _root_.scaledDualConjugate <;> assumption)) := rfl
#print axioms recovered_4

def recovered_5 (L : PosReal) : V → EReal :=
  (((1 / L : PosReal) : EReal) • fun z : V ↦ (g∗) (-z))

                                                                                                
                                            

example : @recovered_5 = (by first | exact @_root_.scaledNegatedDualConjugate | (apply _root_.scaledNegatedDualConjugate <;> assumption) | (intros; apply _root_.scaledNegatedDualConjugate <;> assumption)) := rfl
#print axioms recovered_5

private lemma recovered_6
    (hg_proper : IsProperExtendedRealFunction g)
    (hg_convex : is_convex_function g) (L : PosReal) (w : V) :
    prox[((((1 / L : PosReal) : EReal) • fun z : V ↦ (g∗) (-z)))] w =
      (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (g∗)))] (-w) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.proxNegatedConjugate_eq_negImageScaledConjugateProx")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.proxNegatedConjugate_eq_negImageScaledConjugateProx") (hg_proper := hg_proper) (hg_convex := hg_convex) (L := L) (w := w)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.proxNegatedConjugate_eq_negImageScaledConjugateProx") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.proxNegatedConjugate_eq_negImageScaledConjugateProx") <;> assumption

#print axioms recovered_6

private lemma recovered_7
    (x : E) (v yNext : V) (L : PosReal)
    (hg_proper : IsProperExtendedRealFunction g) (hg_closed : LowerSemicontinuous g)
    (hg_convex : is_convex_function g) :
    yNext ∈ (fun u ↦ -u) '' prox[((((1 / L : PosReal) : EReal) • (g∗)))] ((1 / L : ℝ) • A x - v) ↔
      yNext ∈ dual_proximal_gradient_primal_y_step g A x v L := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.negScaledConjugateProx_mem_iff_memDualPrimalYStep")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.negScaledConjugateProx_mem_iff_memDualPrimalYStep") (x := x) (v := v) (yNext := yNext) (L := L) (hg_proper := hg_proper) (hg_closed := hg_closed) (hg_convex := hg_convex)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.negScaledConjugateProx_mem_iff_memDualPrimalYStep") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.negScaledConjugateProx_mem_iff_memDualPrimalYStep") <;> assumption

#print axioms recovered_7

lemma recovered_8
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yNext v : V) (L : PosReal) :
    yNext ∈ dual_based_proximal_gradient_dual_step
          (fun z : V ↦ (g∗) (-z))
          (fun w ↦ ∇ (fun z : V ↦ (((f∗) (A.adjoint z)).toReal)) w)
          L
          v ↔
    yNext ∈ dual_proximal_gradient_primal_y_step
        g
        A
        (∇ (fun x : E ↦ (((f∗) x).toReal)) (A.adjoint v))
        v
        L := by
  first
  | exact _root_.dualBasedDualStep_iff_memDualPrimalYStepZeroShift
  | exact _root_.dualBasedDualStep_iff_memDualPrimalYStepZeroShift (σ := σ) (h_problem := h_problem) (yNext := yNext) (v := v) (L := L)
  | solve | apply _root_.dualBasedDualStep_iff_memDualPrimalYStepZeroShift <;> assumption
  | solve | symm; apply _root_.dualBasedDualStep_iff_memDualPrimalYStepZeroShift <;> assumption

#print axioms recovered_8

theorem is_dual_proximal_gradient_primal_trajectory.recovered_9
    {σ : PosReal}
    {L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ}
    {y0 : V} {x : ℕ → E} {y : ℕ → V}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (htraj : is_dual_proximal_gradient_primal_trajectory f g A L y0 x y) :
    is_dual_based_proximal_gradient_dual_trajectory F G L y y0 := by
  first
  | exact _root_.is_dual_proximal_gradient_primal_trajectory.toDualTrajectory
  | exact _root_.is_dual_proximal_gradient_primal_trajectory.toDualTrajectory (σ := σ) (L := L) (y0 := y0) (x := x) (y := y) (h_problem := h_problem) (htraj := htraj)
  | solve | apply _root_.is_dual_proximal_gradient_primal_trajectory.toDualTrajectory <;> assumption
  | solve | symm; apply _root_.is_dual_proximal_gradient_primal_trajectory.toDualTrajectory <;> assumption

#print axioms is_dual_proximal_gradient_primal_trajectory.recovered_9

lemma recovered_10
    {W : Type*} {P : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor W P]
    (s : AffineSubspace ℝ P) {x : P} (hx : x ∈ (s : Set P)) :
    x ∈ intrinsicInterior ℝ (s : Set P) := by
  first
  | exact _root_.memIntrinsicInterior_affineSubspace
  | exact _root_.memIntrinsicInterior_affineSubspace (W := W) (P := P) (s := s) (x := x) (hx := hx)
  | solve | apply _root_.memIntrinsicInterior_affineSubspace <;> assumption
  | solve | symm; apply _root_.memIntrinsicInterior_affineSubspace <;> assumption

#print axioms recovered_10

lemma recovered_11
    {S : Set E} {T : Set V} {x : E} {z : V}
    (hx : x ∈ intrinsicInterior ℝ S)
    (hz : z ∈ intrinsicInterior ℝ T) :
    (x, z) ∈ intrinsicInterior ℝ (S ×ˢ T) := by
  first
  | exact _root_.memIntrinsicInterior_prod
  | exact _root_.memIntrinsicInterior_prod (S := S) (T := T) (x := x) (z := z) (hx := hx) (hz := hz)
  | solve | apply _root_.memIntrinsicInterior_prod <;> assumption
  | solve | symm; apply _root_.memIntrinsicInterior_prod <;> assumption

#print axioms recovered_11

lemma recovered_12
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (xz : E × V) :
    composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd) xz ≠ ⊥ := by
  first
  | exact _root_.splitObjective_ne_bot
  | exact _root_.splitObjective_ne_bot (σ := σ) (h_problem := h_problem) (xz := xz)
  | solve | apply _root_.splitObjective_ne_bot <;> assumption
  | solve | symm; apply _root_.splitObjective_ne_bot <;> assumption

#print axioms recovered_12

lemma recovered_13
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    effective_domain (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) =
      effective_domain f ×ˢ effective_domain g := by
  first
  | exact _root_.effectiveDomain_splitObjective
  | exact _root_.effectiveDomain_splitObjective (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.effectiveDomain_splitObjective <;> assumption
  | solve | symm; apply _root_.effectiveDomain_splitObjective <;> assumption

#print axioms recovered_13

lemma recovered_14
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    is_convex_function (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) := by
  first
  | exact _root_.splitObjective_convex
  | exact _root_.splitObjective_convex (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.splitObjective_convex <;> assumption
  | solve | symm; apply _root_.splitObjective_convex <;> assumption

#print axioms recovered_14

lemma recovered_15
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    IsProperExtendedRealFunction (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) := by
  first
  | exact _root_.splitObjective_proper
  | exact _root_.splitObjective_proper (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.splitObjective_proper <;> assumption
  | solve | symm; apply _root_.splitObjective_proper <;> assumption

#print axioms recovered_15

lemma recovered_16
    (f : E → EReal) (g : V → EReal) (A : E →ₗ[ℝ] V) :
    dual_based_proximal_gradient_primal_optimal_value f g A =
      sInf
        (Set.range
          (constrained_problem_objective
            (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
            (Set.univ.graphOn A))) := by
  first
  | exact _root_.splitConstrainedPrimalValue_eq
  | exact _root_.splitConstrainedPrimalValue_eq (f := f) (g := g) (A := A)
  | solve | apply _root_.splitConstrainedPrimalValue_eq <;> assumption
  | solve | symm; apply _root_.splitConstrainedPrimalValue_eq <;> assumption

#print axioms recovered_16

lemma recovered_17
    (A : E →ₗ[ℝ] V) :
    Convex ℝ (Set.univ.graphOn A) := by
  first
  | exact _root_.graphOn_convex
  | exact _root_.graphOn_convex (A := A)
  | solve | apply _root_.graphOn_convex <;> assumption
  | solve | symm; apply _root_.graphOn_convex <;> assumption

#print axioms recovered_17

lemma recovered_18
    (A : E →ₗ[ℝ] V) :
    IsProperExtendedRealFunction (extendedIndicator (Set.univ.graphOn A)) := by
  first
  | exact _root_.graphIndicator_proper
  | exact _root_.graphIndicator_proper (A := A)
  | solve | apply _root_.graphIndicator_proper <;> assumption
  | solve | symm; apply _root_.graphIndicator_proper <;> assumption

#print axioms recovered_18

lemma recovered_19
    (A : E →ₗ[ℝ] V) :
    is_convex_function (extendedIndicator (Set.univ.graphOn A)) := by
  first
  | exact _root_.graphIndicator_convex
  | exact _root_.graphIndicator_convex (A := A)
  | solve | apply _root_.graphIndicator_convex <;> assumption
  | solve | symm; apply _root_.graphIndicator_convex <;> assumption

#print axioms recovered_19

lemma recovered_20
    (A : E →ₗ[ℝ] V) :
    IsCone (Set.univ.graphOn A) := by
  first
  | exact _root_.graphOn_isCone
  | exact _root_.graphOn_isCone (A := A)
  | solve | apply _root_.graphOn_isCone <;> assumption
  | solve | symm; apply _root_.graphOn_isCone <;> assumption

#print axioms recovered_20

lemma recovered_21
    (A : E →ₗ[ℝ] V) :
    Set.univ.graphOn A = (LinearMap.graph A : Set (E × V)) := by
  first
  | exact _root_.graphOn_eq_linearMap_graph
  | exact _root_.graphOn_eq_linearMap_graph (A := A)
  | solve | apply _root_.graphOn_eq_linearMap_graph <;> assumption
  | solve | symm; apply _root_.graphOn_eq_linearMap_graph <;> assumption

#print axioms recovered_21

lemma recovered_22
    {xz : E × V} (hxz : xz ∈ Set.univ.graphOn A) :
    xz ∈ intrinsicInterior ℝ (Set.univ.graphOn A) := by
  first
  | exact _root_.memIntrinsicInterior_graphOn
  | exact _root_.memIntrinsicInterior_graphOn (xz := xz) (hxz := hxz)
  | solve | apply _root_.memIntrinsicInterior_graphOn <;> assumption
  | solve | symm; apply _root_.memIntrinsicInterior_graphOn <;> assumption

#print axioms recovered_22

lemma recovered_23
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    ∃ xHat zHat,
      xHat ∈ intrinsicInterior ℝ (effective_domain f) ∧
        zHat ∈ intrinsicInterior ℝ (effective_domain g) ∧
          (xHat, zHat) ∈ Set.univ.graphOn A := by
  first
  | exact _root_.splitGraphQualificationWitness
  | exact _root_.splitGraphQualificationWitness (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.splitGraphQualificationWitness <;> assumption
  | solve | symm; apply _root_.splitGraphQualificationWitness <;> assumption

#print axioms recovered_23

lemma recovered_24
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    (intrinsicInterior ℝ
        (effective_domain (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))) ∩
      intrinsicInterior ℝ
        (effective_domain (extendedIndicator (Set.univ.graphOn A)))).Nonempty := by
  first
  | exact _root_.splitGraphFenchelQualification_nonempty
  | exact _root_.splitGraphFenchelQualification_nonempty (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.splitGraphFenchelQualification_nonempty <;> assumption
  | solve | symm; apply _root_.splitGraphFenchelQualification_nonempty <;> assumption

#print axioms recovered_24

lemma recovered_25
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    pOpt =
      sInf (Set.range
        (composite_model_objective
          (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
          (extendedIndicator (Set.univ.graphOn A)))) := by
  first
  | exact _root_.splitPrimalValue_eqFenchelPrimalInfimum
  | exact _root_.splitPrimalValue_eqFenchelPrimalInfimum (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.splitPrimalValue_eqFenchelPrimalInfimum <;> assumption
  | solve | symm; apply _root_.splitPrimalValue_eqFenchelPrimalInfimum <;> assumption

#print axioms recovered_25

def recovered_26
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    Module.Dual ℝ (E × V) :=
  (A.dualMap y).comp (LinearMap.fst ℝ E V) -
    y.comp (LinearMap.snd ℝ E V)

                                                                              
                        

example : @recovered_26 = (by first | exact @_root_.graphDual | (apply _root_.graphDual <;> assumption) | (intros; apply _root_.graphDual <;> assumption)) := rfl
#print axioms recovered_26

@[simp] lemma recovered_27
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) (xz : E × V) :
    graphDual A y xz = ((A.dualMap y) xz.1 : ℝ) - y xz.2 := by
  first
  | exact _root_.graphDual_apply
  | exact _root_.graphDual_apply (A := A) (y := y) (xz := xz)
  | solve | apply _root_.graphDual_apply <;> assumption
  | solve | symm; apply _root_.graphDual_apply <;> assumption

#print axioms recovered_27

lemma recovered_28
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) (x : E) :
    graphDual A y (x, A x) = 0 := by
  first
  | exact _root_.graphDual_graph_eq_zero
  | exact _root_.graphDual_graph_eq_zero (A := A) (y := y) (x := x)
  | solve | apply _root_.graphDual_graph_eq_zero <;> assumption
  | solve | symm; apply _root_.graphDual_graph_eq_zero <;> assumption

#print axioms recovered_28

lemma recovered_29
    (A : E →ₗ[ℝ] V) (ψ : Module.Dual ℝ (E × V)) :
    ψ ∈ polar_cone (Set.univ.graphOn A) ↔ ∃ y : Module.Dual ℝ V, ψ = graphDual A y := by
  first
  | exact _root_.memPolarCone_graphOn_iff_exists_graphDual
  | exact _root_.memPolarCone_graphOn_iff_exists_graphDual (A := A) (ψ := ψ)
  | solve | apply _root_.memPolarCone_graphOn_iff_exists_graphDual <;> assumption
  | solve | symm; apply _root_.memPolarCone_graphOn_iff_exists_graphDual <;> assumption

#print axioms recovered_29

lemma recovered_30
    {W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : W → EReal) (η : Module.Dual ℝ W) :
    sInf (Set.range fun x : W ↦ h x - (η x : EReal)) = -conjugate_function h η := by
  first
  | exact _root_.ereal_sInf_range_sub_pairing_eq_neg_conjugate
  | exact _root_.ereal_sInf_range_sub_pairing_eq_neg_conjugate (W := W) (h := h) (η := η)
  | solve | apply _root_.ereal_sInf_range_sub_pairing_eq_neg_conjugate <;> assumption
  | solve | symm; apply _root_.ereal_sInf_range_sub_pairing_eq_neg_conjugate <;> assumption

#print axioms recovered_30

@[simp] lemma recovered_31
    (A : E →ₗ[ℝ] V) (y : Module.Dual ℝ V) :
    graphDual A (-y) = -graphDual A y := by
  first
  | exact _root_.graphDual_neg
  | exact _root_.graphDual_neg (A := A) (y := y)
  | solve | apply _root_.graphDual_neg <;> assumption
  | solve | symm; apply _root_.graphDual_neg <;> assumption

#print axioms recovered_31

lemma recovered_32
    (A : E →ₗ[ℝ] V) :
    support_function (Set.univ.graphOn A) =
      extendedIndicator (Set.range (graphDual A)) := by
  first
  | exact _root_.supportFunction_graphOn_eqIndicator_graphDualRange
  | exact _root_.supportFunction_graphOn_eqIndicator_graphDualRange (A := A)
  | solve | apply _root_.supportFunction_graphOn_eqIndicator_graphDualRange <;> assumption
  | solve | symm; apply _root_.supportFunction_graphOn_eqIndicator_graphDualRange <;> assumption

#print axioms recovered_32

lemma recovered_33
    (A : E →ₗ[ℝ] V) (ψ : Module.Dual ℝ (E × V)) :
    -ψ ∈ Set.range (graphDual A) ↔ ψ ∈ Set.range (graphDual A) := by
  first
  | exact _root_.neg_mem_graphDualRange_iff
  | exact _root_.neg_mem_graphDualRange_iff (A := A) (ψ := ψ)
  | solve | apply _root_.neg_mem_graphDualRange_iff <;> assumption
  | solve | symm; apply _root_.neg_mem_graphDualRange_iff <;> assumption

#print axioms recovered_33

lemma recovered_34
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) (xz : E × V) :
    composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd) xz -
        ((graphDual A y) xz : EReal) =
      dual_based_proximal_gradient_lagrangian f g A xz.1 xz.2 y := by
  first
  | exact _root_.splitObjective_sub_graphDual_eq_lagrangian
  | exact _root_.splitObjective_sub_graphDual_eq_lagrangian (σ := σ) (h_problem := h_problem) (y := y) (xz := xz)
  | solve | apply _root_.splitObjective_sub_graphDual_eq_lagrangian <;> assumption
  | solve | symm; apply _root_.splitObjective_sub_graphDual_eq_lagrangian <;> assumption

#print axioms recovered_34

lemma recovered_35
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) :
    -conjugate_function (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd)) (graphDual A y) =
      dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  first
  | exact _root_.negConjugate_splitObjective_graphDual_eqDualObjective
  | exact _root_.negConjugate_splitObjective_graphDual_eqDualObjective (σ := σ) (h_problem := h_problem) (y := y)
  | solve | apply _root_.negConjugate_splitObjective_graphDual_eqDualObjective <;> assumption
  | solve | symm; apply _root_.negConjugate_splitObjective_graphDual_eqDualObjective <;> assumption

#print axioms recovered_35

lemma recovered_36
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y : Module.Dual ℝ V) :
    fenchel_dual_objective
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A))
        (graphDual A y) =
      dual_based_proximal_gradient_lagrange_dual_objective f g A y := by
  first
  | exact _root_.splitGraphFenchelDualObjective_onGraphDual
  | exact _root_.splitGraphFenchelDualObjective_onGraphDual (σ := σ) (h_problem := h_problem) (y := y)
  | solve | apply _root_.splitGraphFenchelDualObjective_onGraphDual <;> assumption
  | solve | symm; apply _root_.splitGraphFenchelDualObjective_onGraphDual <;> assumption

#print axioms recovered_36

lemma recovered_37
    (ψ : Module.Dual ℝ (E × V))
    (hψ : ψ ∉ Set.range (graphDual A)) :
    fenchel_dual_objective
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A))
        ψ = ⊥ := by
  first
  | exact _root_.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange
  | exact _root_.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange (ψ := ψ) (hψ := hψ)
  | solve | apply _root_.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange <;> assumption
  | solve | symm; apply _root_.splitGraphFenchelDualObjective_eqBot_of_notMemGraphDualRange <;> assumption

#print axioms recovered_37

lemma recovered_38
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    fenchel_dual_problem_value
        (composite_model_objective (f ∘ Prod.fst) (g ∘ Prod.snd))
        (extendedIndicator (Set.univ.graphOn A)) =
      dual_based_proximal_gradient_lagrange_dual_problem_value f g A := by
  first
  | exact _root_.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue
  | exact _root_.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue <;> assumption
  | solve | symm; apply _root_.splitGraphFenchelDualProblemValue_eqLagrangeDualProblemValue <;> assumption

#print axioms recovered_38

lemma recovered_39
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ) :
    pOpt = qOpt := by
  first
  | exact _root_.dualBasedProximalGradientProblemStrongDualityLocal
  | exact _root_.dualBasedProximalGradientProblemStrongDualityLocal (σ := σ) (h_problem := h_problem)
  | solve | apply _root_.dualBasedProximalGradientProblemStrongDualityLocal <;> assumption
  | solve | symm; apply _root_.dualBasedProximalGradientProblemStrongDualityLocal <;> assumption

#print axioms recovered_39

lemma recovered_40
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (xStar : E)
    (hxStar : IsMinOn (composite_model_objective f (g ∘ A)) Set.univ xStar) :
    composite_model_objective f (g ∘ A) xStar = qOpt := by
  first
  | exact _root_.primalMinimizerValue_eqDualProblemValue
  | exact _root_.primalMinimizerValue_eqDualProblemValue (σ := σ) (h_problem := h_problem) (xStar := xStar) (hxStar := hxStar)
  | solve | apply _root_.primalMinimizerValue_eqDualProblemValue <;> assumption
  | solve | symm; apply _root_.primalMinimizerValue_eqDualProblemValue <;> assumption

#print axioms recovered_40

lemma recovered_41
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    (f∗) (A.adjoint yBar) =
      (((inner ℝ xBar (A.adjoint yBar) : ℝ) : EReal) - f xBar) := by
  first
  | exact _root_.conjugatePrimal_eqPairingSub_of_memPrimalArgmax
  | exact _root_.conjugatePrimal_eqPairingSub_of_memPrimalArgmax (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.conjugatePrimal_eqPairingSub_of_memPrimalArgmax <;> assumption
  | solve | symm; apply _root_.conjugatePrimal_eqPairingSub_of_memPrimalArgmax <;> assumption

#print axioms recovered_41

private lemma recovered_42 (a : EReal) (r : ℝ) :
    -(a - (r : EReal)) = ((r : EReal) - a) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_sub_real")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_sub_real") (a := a) (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_sub_real") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_sub_real") <;> assumption

#print axioms recovered_42

private lemma recovered_43 (a : EReal) (r : ℝ) :
    -(((r : EReal)) - a) = a - (r : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_real_sub")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_real_sub") (a := a) (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_real_sub") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_neg_real_sub") <;> assumption

#print axioms recovered_43

lemma recovered_44
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar) :
    IsMinOn
      (fun x : E ↦ f x - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal)))
      Set.univ xBar := by
  first
  | exact _root_.isMinOn_shifted_objective_of_mem_primalArgmax
  | exact _root_.isMinOn_shifted_objective_of_mem_primalArgmax (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (hxBar := hxBar)
  | solve | apply _root_.isMinOn_shifted_objective_of_mem_primalArgmax <;> assumption
  | solve | symm; apply _root_.isMinOn_shifted_objective_of_mem_primalArgmax <;> assumption

#print axioms recovered_44

lemma recovered_45
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (xStar : E)
    (hxStar : IsMinOn (composite_model_objective f (g ∘ A)) Set.univ xStar) :
    xStar ∈ effective_domain f := by
  first
  | exact _root_.primalMinimizer_mem_effectiveDomain
  | exact _root_.primalMinimizer_mem_effectiveDomain (σ := σ) (h_problem := h_problem) (xStar := xStar) (hxStar := hxStar)
  | solve | apply _root_.primalMinimizer_mem_effectiveDomain <;> assumption
  | solve | symm; apply _root_.primalMinimizer_mem_effectiveDomain <;> assumption

#print axioms recovered_45

lemma recovered_46
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V) :
    effective_domain
        (fun x : E ↦ f x - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal))) =
      effective_domain f := by
  first
  | exact _root_.shiftedObjective_effectiveDomain_eq
  | exact _root_.shiftedObjective_effectiveDomain_eq (σ := σ) (h_problem := h_problem) (yBar := yBar)
  | solve | apply _root_.shiftedObjective_effectiveDomain_eq <;> assumption
  | solve | symm; apply _root_.shiftedObjective_effectiveDomain_eq <;> assumption

#print axioms recovered_46

lemma recovered_47
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar)
    (x : E)
    (hx : x ∈ effective_domain f) :
    ((((σ : ℝ) / 2) * ‖x - xBar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      (f x - (((inner ℝ x (A.adjoint yBar) : ℝ) : EReal))) -
        (f xBar - (((inner ℝ xBar (A.adjoint yBar) : ℝ) : EReal))) := by
  first
  | exact _root_.shiftedObjective_gap_ge_halfSigmaSqdist_of_memPrimalArgmax
  | exact _root_.shiftedObjective_gap_ge_halfSigmaSqdist_of_memPrimalArgmax (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (hxBar := hxBar) (x := x) (hx := hx)
  | solve | apply _root_.shiftedObjective_gap_ge_halfSigmaSqdist_of_memPrimalArgmax <;> assumption
  | solve | symm; apply _root_.shiftedObjective_gap_ge_halfSigmaSqdist_of_memPrimalArgmax <;> assumption

#print axioms recovered_47

private lemma recovered_48
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (z : V) :
    -((g∗) (-yBar)) ≤ g z + (((inner ℝ yBar z : ℝ) : EReal)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.fenchel_neg_conjugate_le_primal_plus_pairing")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.fenchel_neg_conjugate_le_primal_plus_pairing") (σ := σ) (h_problem := h_problem) (yBar := yBar) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.fenchel_neg_conjugate_le_primal_plus_pairing") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.fenchel_neg_conjugate_le_primal_plus_pairing") <;> assumption

#print axioms recovered_48

private lemma recovered_49 (a b : EReal) (r : ℝ) :
    a + ((r : EReal) + (-((r : EReal)) - b)) = a - b := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_add_real_cancel_sub")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_add_real_cancel_sub") (a := a) (b := b) (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_add_real_cancel_sub") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_add_real_cancel_sub") <;> assumption

#print axioms recovered_49

private lemma recovered_50 (a b : EReal) (r : ℝ) :
    (a - ((r : EReal))) + (b + ((r : EReal))) = a + b := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_sub_real_add_real_cancel")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_sub_real_add_real_cancel") (a := a) (b := b) (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_sub_real_add_real_cancel") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.ereal_sub_real_add_real_cancel") <;> assumption

#print axioms recovered_50

private lemma recovered_51
    {σ : PosReal}
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V) :
    q yBar ≠ ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.dual_objective_ne_top")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.dual_objective_ne_top") (σ := σ) (h_problem := h_problem) (yBar := yBar)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.dual_objective_ne_top") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8.0.dual_objective_ne_top") <;> assumption

#print axioms recovered_51

lemma recovered_52
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar xStar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar)
    (hxStar : IsMinOn (composite_model_objective f (g ∘ A)) Set.univ xStar) :
    ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) + q yBar ≤
      composite_model_objective f (g ∘ A) xStar := by
  first
  | exact _root_.half_sigma_sqdist_add_dualObjective_le_primalValue_of_primalArgmax
  | exact _root_.half_sigma_sqdist_add_dualObjective_le_primalValue_of_primalArgmax (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (xStar := xStar) (hxBar := hxBar) (hxStar := hxStar)
  | solve | apply _root_.half_sigma_sqdist_add_dualObjective_le_primalValue_of_primalArgmax <;> assumption
  | solve | symm; apply _root_.half_sigma_sqdist_add_dualObjective_le_primalValue_of_primalArgmax <;> assumption

#print axioms recovered_52

theorem recovered_53
    (σ : PosReal)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (yBar : V)
    (xBar xStar : E)
    (hxBar : xBar ∈ dual_proximal_gradient_primal_x_argmax f A yBar)
    (hxStar : IsMinOn (composite_model_objective f (g ∘ A)) Set.univ xStar) :
    ((((σ : ℝ) / 2) * ‖xBar - xStar‖ ^ (2 : ℕ) : ℝ) : EReal) ≤
      qOpt - q yBar := by
  first
  | exact _root_.dualGap_dominates_halfSigmaSqdist_of_primalArgmax
  | exact _root_.dualGap_dominates_halfSigmaSqdist_of_primalArgmax (σ := σ) (h_problem := h_problem) (yBar := yBar) (xBar := xBar) (xStar := xStar) (hxBar := hxBar) (hxStar := hxStar)
  | solve | apply _root_.dualGap_dominates_halfSigmaSqdist_of_primalArgmax <;> assumption
  | solve | symm; apply _root_.dualGap_dominates_halfSigmaSqdist_of_primalArgmax <;> assumption

#print axioms recovered_53

theorem recovered_54
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (x : ℕ → E) (y : ℕ → V)
    (htraj : is_dual_based_proximal_gradient_dual_trajectory F G L y y0)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax f A (y k))
    (xStar : E)
    (hxStar : IsMinOn (composite_model_objective f (g ∘ A)) Set.univ xStar)
    (yStar : V)
    (hyStar : q yStar = qOpt)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((σ : ℝ) * (k : ℝ)) := by
  first
  | exact _root_.dual_proximal_gradient_primal_sequence_sqdist_le_of_dual_trajectory
  | exact _root_.dual_proximal_gradient_primal_sequence_sqdist_le_of_dual_trajectory (σ := σ) (L := L) (h_problem := h_problem) (y0 := y0) (x := x) (y := y) (htraj := htraj) (hx := hx) (xStar := xStar) (hxStar := hxStar) (yStar := yStar) (hyStar := hyStar) (k := k) (hk := hk)
  | solve | apply _root_.dual_proximal_gradient_primal_sequence_sqdist_le_of_dual_trajectory <;> assumption
  | solve | symm; apply _root_.dual_proximal_gradient_primal_sequence_sqdist_le_of_dual_trajectory <;> assumption

#print axioms recovered_54

theorem recovered_55
    (σ : PosReal)
    (L : DualBasedProximalGradientDualStepsizeParameter A.toContinuousLinearMap σ)
    (h_problem : IsDualBasedProximalGradientProblem f g A σ)
    (y0 : V) (x : ℕ → E) (y : ℕ → V)
    (htraj : is_dual_proximal_gradient_primal_trajectory f g A L y0 x y)
    (xStar : E)
    (hxStar : IsMinOn (composite_model_objective f (g ∘ A)) Set.univ xStar)
    (yStar : V)
    (hyStar : q yStar = qOpt)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      (L : ℝ) * ‖y0 - yStar‖ ^ (2 : ℕ) / ((σ : ℝ) * (k : ℝ)) := by
  first
  | exact _root_.dual_proximal_gradient_primal_sequence_sqdist_le
  | exact _root_.dual_proximal_gradient_primal_sequence_sqdist_le (σ := σ) (L := L) (h_problem := h_problem) (y0 := y0) (x := x) (y := y) (htraj := htraj) (xStar := xStar) (hxStar := hxStar) (yStar := yStar) (hyStar := hyStar) (k := k) (hk := hk)
  | solve | apply _root_.dual_proximal_gradient_primal_sequence_sqdist_le <;> assumption
  | solve | symm; apply _root_.dual_proximal_gradient_primal_sequence_sqdist_le <;> assumption

#print axioms recovered_55
end


end


end Recovery_F_484e3dca02bc7ec35c3e22aa
