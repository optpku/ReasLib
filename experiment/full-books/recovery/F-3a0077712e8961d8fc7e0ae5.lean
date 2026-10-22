import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Lemma_2_4
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_8
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Proposition_5_17
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_25
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Algorithm_10_6
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Lemma_10_33
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Theorem_10_21
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_3
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Algorithm_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_15
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_17
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_4
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_8
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_9
import ReasLib.Analysis.Convex.Conjugate.Smooth
import ReasLib.Analysis.Convex.StrongConvexity
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_3a0077712e8961d8fc7e0ae5

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name



























                                                                               

noncomputable section

universe u

open scoped BigOperators
open scoped Gradient

section

variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

                                                                                               
      

                                                                                      
                                                    
                                                                                           
                          
                                                                                               
                                         
                                                                                           
                                                                                           
                                                                        
                                                                             
                                                                                                 
                                                     

                                                                                                 
                                                                                             
                                                                                          
                                                                                          

section

variable (σ : PosReal) (f g1 g2 : E → EReal)

local notation "F" => composite_model_objective f g1
local notation "A" => (LinearMap.id : E →ₗ[ℝ] E)
local notation "L" =>
  (dual_based_proximal_gradient_identity_stepsize_parameter (E := E) σ :
    DualBasedProximalGradientDualStepsizeParameter (ContinuousLinearMap.id ℝ E) σ)
local notation "pRed" => composite_model_objective F g2
local notation "qRed" => dual_based_proximal_gradient_lagrange_dual_objective_primal F g2 A
local notation "qRedOpt" => dual_based_proximal_gradient_lagrange_dual_problem_value F g2 A
local notation "FRedDual" =>
  fun z : E ↦ dual_based_proximal_gradient_dual_F_term F A (InnerProductSpace.toDualMap ℝ E z)
local notation "GRedDual" =>
  fun z : E ↦ dual_based_proximal_gradient_dual_G_term g2 (InnerProductSpace.toDualMap ℝ E z)
local notation "gradFRed" => fun z : E ↦ ∇ (fun z' : E ↦ EReal.toReal (FRedDual z')) z

namespace IsDualBlockProximalGradientProblem

                                                                                  
                 

private lemma recovered_0
    {S T : Set E} {x : E}
    (hxS : x ∈ intrinsicInterior ℝ S)
    (hxT : x ∈ intrinsicInterior ℝ T) :
    x ∈ intrinsicInterior ℝ (S ∩ T) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_inter")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_inter") (S := S) (T := T) (x := x) (hxS := hxS) (hxT := hxT)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_inter") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_inter") <;> assumption

#print axioms IsDualBlockProximalGradientProblem.recovered_0

private lemma recovered_1
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    effective_domain F = effective_domain f ∩ effective_domain g1 := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedEffectiveDomain_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedEffectiveDomain_eq") (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedEffectiveDomain_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedEffectiveDomain_eq") <;> assumption

#print axioms IsDualBlockProximalGradientProblem.recovered_1

private lemma recovered_2
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    {x : E}
    (hx_f : x ∈ intrinsicInterior ℝ (effective_domain f))
    (hx_g1 : x ∈ intrinsicInterior ℝ (effective_domain g1)) :
    x ∈ intrinsicInterior ℝ (effective_domain F) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_reducedEffectiveDomain")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_reducedEffectiveDomain") (h_problem := h_problem) (x := x) (hx_f := hx_f) (hx_g1 := hx_g1)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_reducedEffectiveDomain") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.mem_intrinsicInterior_reducedEffectiveDomain") <;> assumption

#print axioms IsDualBlockProximalGradientProblem.recovered_2

private lemma recovered_3
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    StrongConvexOn (effective_domain F) (σ : ℝ) (fun x ↦ (F x).toReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedStronglyConvex")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedStronglyConvex") (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedStronglyConvex") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.IsDualBlockProximalGradientProblem.reducedStronglyConvex") <;> assumption

#print axioms IsDualBlockProximalGradientProblem.recovered_3

theorem recovered_4
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    IsDualBasedProximalGradientProblem F g2 A σ := by
  first
  | exact _root_.IsDualBlockProximalGradientProblem.toReducedProblem
  | exact _root_.IsDualBlockProximalGradientProblem.toReducedProblem (h_problem := h_problem)
  | solve | apply _root_.IsDualBlockProximalGradientProblem.toReducedProblem <;> assumption
  | solve | symm; apply _root_.IsDualBlockProximalGradientProblem.toReducedProblem <;> assumption

#print axioms IsDualBlockProximalGradientProblem.recovered_4
end IsDualBlockProximalGradientProblem

                                                                                                
                                              

private lemma recovered_5
    (h : E → EReal) (x : E) :
    conjugate_function (h∗) (InnerProductSpace.toDualMap ℝ E x) =
      conjugate_function (conjugate_function h) (Module.Dual.eval ℝ E x) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_biconjugateEval")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_biconjugateEval") (h := h) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_biconjugateEval") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_biconjugateEval") <;> assumption

#print axioms recovered_5

private lemma recovered_6
    (h : E → EReal)
    (hh_proper : IsProperExtendedRealFunction h)
    (hh_closed : LowerSemicontinuous h)
    (hh_convex : is_convex_function h)
    (x : E) :
    conjugate_function (h∗) (InnerProductSpace.toDualMap ℝ E x) = h x := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_self")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_self") (h := h) (hh_proper := hh_proper) (hh_closed := hh_closed) (hh_convex := hh_convex) (x := x)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_self") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugatePrimalDual_eq_self") <;> assumption

#print axioms recovered_6

private lemma recovered_7
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    conjugate_function (conjugate_function (f∗) + conjugate_function (g1∗))
        (Module.Dual.eval ℝ E y) =
      (F∗) y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugateSumOfPrimalConjugates_eq_reducedConjugate")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugateSumOfPrimalConjugates_eq_reducedConjugate") (h_problem := h_problem) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugateSumOfPrimalConjugates_eq_reducedConjugate") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.conjugateSumOfPrimalConjugates_eq_reducedConjugate") <;> assumption

#print axioms recovered_7

private lemma recovered_8
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    (F∗) y ≠ ⊥ ∧ (F∗) y < ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugateFinite")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugateFinite") (h_problem := h_problem) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugateFinite") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugateFinite") <;> assumption

#print axioms recovered_8

private lemma recovered_9
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y z : E) :
    (F∗) y ≤ (f∗) (z + y) + (g1∗) (-z) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_le_firstBlockSlice")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_le_firstBlockSlice") (h_problem := h_problem) (y := y) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_le_firstBlockSlice") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_le_firstBlockSlice") <;> assumption

#print axioms recovered_9

private lemma recovered_10
    (y : E) :
    sInf (Set.range fun z : E ↦ (f∗) (z + y) + (g1∗) (-z)) = ((f∗) □ (g1∗)) y := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockSlice_sInf_eq_infimalConvolution")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockSlice_sInf_eq_infimalConvolution") (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockSlice_sInf_eq_infimalConvolution") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockSlice_sInf_eq_infimalConvolution") <;> assumption

#print axioms recovered_10

private lemma recovered_11
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    ∀ y : E, ∃ r : ℝ, (((f∗) □ (g1∗)) y) = (r : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockDualInfimalConvolution_realValued")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockDualInfimalConvolution_realValued") (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockDualInfimalConvolution_realValued") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.firstBlockDualInfimalConvolution_realValued") <;> assumption

#print axioms recovered_11

private lemma recovered_12
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    (F∗) y = sInf (Set.range fun z : E ↦ (f∗) (z + y) + (g1∗) (-z)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_eq_infimalConvolutionFirstBlock")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_eq_infimalConvolutionFirstBlock") (h_problem := h_problem) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_eq_infimalConvolutionFirstBlock") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedConjugate_eq_infimalConvolutionFirstBlock") <;> assumption

#print axioms recovered_12

private theorem recovered_13
    {α : Type*} (φ : α → EReal) (r : ℝ) :
    sInf (Set.range fun a : α ↦ φ a + (r : EReal)) = sInf (Set.range φ) + (r : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.ereal_sInf_range_add_finite")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.ereal_sInf_range_add_finite") (α := α) (φ := φ) (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.ereal_sInf_range_add_finite") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.ereal_sInf_range_add_finite") <;> assumption

#print axioms recovered_13

private lemma recovered_14
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : Fin 2 → E) :
    q(f, ![g1, g2]) y ≤ qRed (y 1) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_le_reducedDualObjectiveSecond")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_le_reducedDualObjectiveSecond") (h_problem := h_problem) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_le_reducedDualObjectiveSecond") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_le_reducedDualObjectiveSecond") <;> assumption

#print axioms recovered_14

private lemma recovered_15
    (z y : E) :
    q(f, ![g1, g2]) ![z, y] =
      -((f∗) (z + y)) - ((g1∗) (-z) + (g2∗) (-y)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_firstSecondSlice_apply")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_firstSecondSlice_apply") (z := z) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_firstSecondSlice_apply") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.blockDualObjective_firstSecondSlice_apply") <;> assumption

#print axioms recovered_15

private lemma recovered_16
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y : E) :
    qRed y = sSup (Set.range fun z : E ↦ q(f, ![g1, g2]) ![z, y]) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjective_eq_sSup_blockFirstSlice")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjective_eq_sSup_blockFirstSlice") (h_problem := h_problem) (y := y)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjective_eq_sSup_blockFirstSlice") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjective_eq_sSup_blockFirstSlice") <;> assumption

#print axioms recovered_16

private lemma recovered_17 :
    qRedOpt = sSup (Set.range qRed) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_eq_sSup_primal")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_eq_sSup_primal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_eq_sSup_primal") <;> assumption

#print axioms recovered_17

private lemma recovered_18
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    qRedOpt = q_opt(f, ![g1, g2]) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_eq_blockDualProblemValue")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_eq_blockDualProblemValue") (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_eq_blockDualProblemValue") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_eq_blockDualProblemValue") <;> assumption

#print axioms recovered_18

theorem recovered_19
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    {yStar : Fin 2 → E}
    (hyStar : yStar ∈ Λ*(f, ![g1, g2])) :
    qRed (yStar 1) = qRedOpt := by
  first
  | exact _root_.reduced_dual_eq_problem_value_of_mem_optimal_set
  | exact _root_.reduced_dual_eq_problem_value_of_mem_optimal_set (h_problem := h_problem) (yStar := yStar) (hyStar := hyStar)
  | solve | apply _root_.reduced_dual_eq_problem_value_of_mem_optimal_set <;> assumption
  | solve | symm; apply _root_.reduced_dual_eq_problem_value_of_mem_optimal_set <;> assumption

#print axioms recovered_19

private lemma recovered_20
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ) :
    ∃ xMin : E, IsMinOn pRed Set.univ xMin := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.existsReducedPrimalMinimizer")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.existsReducedPrimalMinimizer") (h_problem := h_problem)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.existsReducedPrimalMinimizer") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.existsReducedPrimalMinimizer") <;> assumption

#print axioms recovered_20

theorem recovered_21
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    {yStar : Fin 2 → E}
    (hyStar : yStar ∈ Λ*(f, ![g1, g2]))
    {xStar : E}
    (hxStar : xStar ∈ dual_proximal_gradient_primal_x_argmax F A (yStar 1)) :
    IsMinOn pRed Set.univ xStar := by
  first
  | exact _root_.isMinOn_of_mem_reduced_argmax_of_mem_optimal_set
  | exact _root_.isMinOn_of_mem_reduced_argmax_of_mem_optimal_set (h_problem := h_problem) (yStar := yStar) (hyStar := hyStar) (xStar := xStar) (hxStar := hxStar)
  | solve | apply _root_.isMinOn_of_mem_reduced_argmax_of_mem_optimal_set <;> assumption
  | solve | symm; apply _root_.isMinOn_of_mem_reduced_argmax_of_mem_optimal_set <;> assumption

#print axioms recovered_21

private lemma recovered_22
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (y0 : E) (x y : ℕ → E)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax F A (y k))
    (xStar : E)
    (hxStarRed : IsMinOn (composite_model_objective F (g2 ∘ A)) Set.univ xStar)
    (yStar : E)
    (k : ℕ)
    (hgapRate :
      qRedOpt - qRed (y k) ≤
        ((2 * ((σ : ℝ)⁻¹) * ‖y0 - yStar‖ ^ (2 : ℕ) /
            ((k + 1 : ℝ) ^ (2 : ℕ)) : ℝ) : EReal)) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      4 * ‖y0 - yStar‖ ^ (2 : ℕ) /
        (((σ : ℝ) ^ (2 : ℕ)) * ((k + 1 : ℝ) ^ (2 : ℕ))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedPrimalSqdist_le_of_dualGapRate")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedPrimalSqdist_le_of_dualGapRate") (hRed := hRed) (y0 := y0) (x := x) (y := y) (hx := hx) (xStar := xStar) (hxStarRed := hxStarRed) (yStar := yStar) (k := k) (hgapRate := hgapRate)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedPrimalSqdist_le_of_dualGapRate") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedPrimalSqdist_le_of_dualGapRate") <;> assumption

#print axioms recovered_22

private lemma recovered_23
    {y0 : E} {u : ℕ → E} {y w : ℕ → E} {t : ℕ → ℝ}
    (htraj : IsFastDualProximalGradientPrimalTrajectory F g2 A σ L y0 u y w t) :
    ∀ n : ℕ, t n = fista_momentum_sequence n := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedMomentum_eqCanonical")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedMomentum_eqCanonical") (y0 := y0) (u := u) (y := y) (w := w) (t := t) (htraj := htraj)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedMomentum_eqCanonical") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.fastReducedMomentum_eqCanonical") <;> assumption

#print axioms recovered_23

private lemma recovered_24
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (z : E) :
    FRedDual z ≠ ⊥ ∧ FRedDual z < ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_finite")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_finite") (hRed := hRed) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_finite") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_finite") <;> assumption

#print axioms recovered_24

private lemma recovered_25
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (z : E) :
    (((FRedDual z).toReal : ℝ) : EReal) = FRedDual z := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_coeToReal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_coeToReal") (hRed := hRed) (z := z)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_coeToReal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewSmoothTerm_coeToReal") <;> assumption

#print axioms recovered_25

private lemma recovered_26
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ) :
    composite_model_objective (Function.toEReal fun z : E ↦ (FRedDual z).toReal) GRedDual =
      composite_model_objective FRedDual GRedDual := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewObjective_eq_realLift")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewObjective_eq_realLift") (hRed := hRed)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewObjective_eq_realLift") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualMinimizationViewObjective_eq_realLift") <;> assumption

#print axioms recovered_26

private lemma recovered_27
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (yStar : E)
    (hqStar : qRed yStar = qRedOpt) :
    qRedOpt ≠ ⊤ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_top_of_optimal")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_top_of_optimal") (hRed := hRed) (yStar := yStar) (hqStar := hqStar)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_top_of_optimal") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_top_of_optimal") <;> assumption

#print axioms recovered_27

private lemma recovered_28
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ) :
    qRedOpt ≠ ⊥ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_bot")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_bot") (hRed := hRed)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_bot") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualProblemValue_ne_bot") <;> assumption

#print axioms recovered_28

private lemma recovered_29
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (yStar : E)
    (hqStar : qRed yStar = qRedOpt) :
    (((-EReal.toReal qRedOpt : ℝ)) : EReal) = -qRedOpt := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedNegToRealDualProblemValue_eq")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedNegToRealDualProblemValue_eq") (hRed := hRed) (yStar := yStar) (hqStar := hqStar)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedNegToRealDualProblemValue_eq") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedNegToRealDualProblemValue_eq") <;> assumption

#print axioms recovered_29

private lemma recovered_30
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (y : ℕ → E)
    (yStar : E)
    (hqStar : qRed yStar = qRedOpt)
    (k : ℕ) :
    qRedOpt - qRed (y k) =
      composite_model_objective FRedDual GRedDual (y k) -
        (((-EReal.toReal qRedOpt : ℝ)) : EReal) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGap_eq_compositeGap")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGap_eq_compositeGap") (hRed := hRed) (y := y) (yStar := yStar) (hqStar := hqStar) (k := k)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGap_eq_compositeGap") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGap_eq_compositeGap") <;> assumption

#print axioms recovered_30

private lemma recovered_31
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (y : ℕ → E)
    (yStar : E)
    (hqStar : qRed yStar = qRedOpt)
    (k : ℕ)
    {rhs : EReal}
    (hgap :
      composite_model_objective FRedDual GRedDual (y k) -
          (((-EReal.toReal qRedOpt : ℝ)) : EReal) ≤ rhs) :
    qRedOpt - qRed (y k) ≤ rhs := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGapLe_ofCompositeGapLe")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGapLe_ofCompositeGapLe") (hRed := hRed) (y := y) (yStar := yStar) (hqStar := hqStar) (k := k) (rhs := rhs) (hgap := hgap)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGapLe_ofCompositeGapLe") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualObjectiveGapLe_ofCompositeGapLe") <;> assumption

#print axioms recovered_31

private lemma recovered_32
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    (y : ℕ → E)
    (k : ℕ)
    {rhs : EReal}
    (hgap :
      composite_model_objective
          (Function.toEReal fun z : E ↦ (FRedDual z).toReal)
          GRedDual
          (y k) -
        (((-EReal.toReal qRedOpt : ℝ)) : EReal) ≤ rhs) :
    composite_model_objective FRedDual GRedDual (y k) -
        (((-EReal.toReal qRedOpt : ℝ)) : EReal) ≤ rhs := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedCompositeGapLe_ofRealLiftGapLe")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedCompositeGapLe_ofRealLiftGapLe") (hRed := hRed) (y := y) (k := k) (rhs := rhs) (hgap := hgap)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedCompositeGapLe_ofRealLiftGapLe") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedCompositeGapLe_ofRealLiftGapLe") <;> assumption

#print axioms recovered_32

private lemma recovered_33
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    {y w : ℕ → E} {k : ℕ}
    (hy_step :
      y (k + 1) ∈
        dual_proximal_gradient_primal_y_step
          g2
          A
          (∇ (fun z : E ↦ ((F∗) z).toReal) (w k))
          (w k)
          (L : PosReal)) :
    y (k + 1) ∈
      dual_based_proximal_gradient_dual_step
        (fun z : E ↦ (g2∗) (-z))
        (fun z ↦ ∇ (fun z' : E ↦ ((F∗) z').toReal) z)
        (L : PosReal)
        (w k) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualTrajectoryDualStep_ofPrimalStep")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualTrajectoryDualStep_ofPrimalStep") (hRed := hRed) (y := y) (w := w) (k := k) (hy_step := hy_step)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualTrajectoryDualStep_ofPrimalStep") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedDualTrajectoryDualStep_ofPrimalStep") <;> assumption

#print axioms recovered_33

private lemma recovered_34
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    {y0 : E} {u : ℕ → E} {y w : ℕ → E} {t : ℕ → ℝ}
    (htraj : IsFastDualProximalGradientPrimalTrajectory F g2 A σ L y0 u y w t)
    (k : ℕ) :
    y (k + 1) ∈
      dual_based_proximal_gradient_dual_step
        (fun z : E ↦ (g2∗) (-z))
        (fun z ↦ ∇ (fun z' : E ↦ ((F∗) z').toReal) z)
        (L : PosReal)
        (w k) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedFastDualTrajectory_dualStep")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedFastDualTrajectory_dualStep") (hRed := hRed) (y0 := y0) (u := u) (y := y) (w := w) (t := t) (htraj := htraj) (k := k)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedFastDualTrajectory_dualStep") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedFastDualTrajectory_dualStep") <;> assumption

#print axioms recovered_34

private lemma recovered_35
    (hRed : IsDualBasedProximalGradientProblem F g2 A σ)
    {y0 : E} {u : ℕ → E} {y w : ℕ → E} {t : ℕ → ℝ}
    (htraj : IsFastDualProximalGradientPrimalTrajectory F g2 A σ L y0 u y w t) :
    IsFastDualProximalGradientDualTrajectory
      ((LinearMap.id : E →ₗ[ℝ] E).toContinuousLinearMap)
      σ
      GRedDual
      gradFRed
      L
      y0
      y
      w := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedPrimalTrajectory_toDualTrajectory")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedPrimalTrajectory_toDualTrajectory") (hRed := hRed) (y0 := y0) (u := u) (y := y) (w := w) (t := t) (htraj := htraj)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedPrimalTrajectory_toDualTrajectory") <;> assumption
  | solve | symm; apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Theorem_12_19.0.reducedPrimalTrajectory_toDualTrajectory") <;> assumption

#print axioms recovered_35

theorem recovered_36
    (h_problem : IsDualBlockProximalGradientProblem f ![g1, g2] σ)
    (y0 : E) (u x : ℕ → E) (y w : ℕ → E) (t : ℕ → ℝ)
    (htraj : IsFastDualProximalGradientPrimalTrajectory F g2 A σ L y0 u y w t)
    (hx : ∀ k : ℕ, x k ∈ dual_proximal_gradient_primal_x_argmax F A (y k))
    (yStar : Fin 2 → E)
    (hyStar : yStar ∈ Λ*(f, ![g1, g2]))
    (xStar : E)
    (hxStar : xStar ∈ dual_proximal_gradient_primal_x_argmax F A (yStar 1))
    (k : ℕ) (hk : 1 ≤ k) :
    ‖x k - xStar‖ ^ (2 : ℕ) ≤
      4 * ‖y0 - yStar 1‖ ^ (2 : ℕ) /
        (((σ : ℝ) ^ (2 : ℕ)) * ((k + 1 : ℝ) ^ (2 : ℕ))) := by
  first
  | exact _root_.accelerated_dual_block_proximal_gradient_primal_sqdist_le
  | exact _root_.accelerated_dual_block_proximal_gradient_primal_sqdist_le (h_problem := h_problem) (y0 := y0) (u := u) (x := x) (y := y) (w := w) (t := t) (htraj := htraj) (hx := hx) (yStar := yStar) (hyStar := hyStar) (xStar := xStar) (hxStar := hxStar) (k := k) (hk := hk)
  | solve | apply _root_.accelerated_dual_block_proximal_gradient_primal_sqdist_le <;> assumption
  | solve | symm; apply _root_.accelerated_dual_block_proximal_gradient_primal_sqdist_le <;> assumption

#print axioms recovered_36
end

end


end


end Recovery_F_3a0077712e8961d8fc7e0ae5
