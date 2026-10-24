import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_3
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_4
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Lemma_11_2
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_f756b00d7fab3845029bbd5a




                                                                               

noncomputable section

universe u v

open scoped BigOperators Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]

variable [Fintype ι]

                                                                                                
                                                                                
                                                                                                  
                                                                                              
                                                                                                
                                                                                              

namespace IsBlockProximalGradientProblem

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Li : (i : ι) → PosReal}

local notation "F" => composite_model_objective f (separableSum g)

                                       
                                                                                               
                                                          
                                                                                               
                                                                                            
                                                                                                
                                                 
                                                                                            
                                                  

                                                                                                   
                                                                                             
                                                                                        

omit [Fintype ι] in
                                                                                                 
                 

theorem recovered_0
    {x : (j : ι) → Ei j} (i : ι)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f)) :
    Convex ℝ {d : Ei i | x + 𝒰[i] d ∈ interior (effective_domain f)} := by
  first
  | exact _root_.IsBlockProximalGradientProblem.blockCoordinateSliceDomainConvexOfConvexEffectiveDomain
  | exact _root_.IsBlockProximalGradientProblem.blockCoordinateSliceDomainConvexOfConvexEffectiveDomain (x := x) (i := i) (hf_effective_domain_convex := hf_effective_domain_convex)
  | solve | apply _root_.IsBlockProximalGradientProblem.blockCoordinateSliceDomainConvexOfConvexEffectiveDomain <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.blockCoordinateSliceDomainConvexOfConvexEffectiveDomain <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_0

theorem recovered_1
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [CompleteSpace (Ei i)] (M : PosReal) {x : (j : ι) → Ei j}
    (h_block_gradient_lipschitz :
      ∀ (x : (i : ι) → Ei i) (d : Ei i)
        (_ : x ∈ interior (effective_domain f))
        (_ : block_coordinate_update x i d ∈ interior (effective_domain f)),
          ‖block_gradient i x - block_gradient i (block_coordinate_update x i d)‖ ≤
            (M : ℝ) * ‖d‖) :
    is_l_smooth_on
      (block_coordinate_slice f x i)
      {d : Ei i | x + 𝒰[i] d ∈ interior (effective_domain f)}
      (PosReal.toNNReal M) := by
  first
  | exact _root_.IsBlockProximalGradientProblem.blockCoordinateSliceIsLSmoothOnOfBlockLipschitz
  | exact _root_.IsBlockProximalGradientProblem.blockCoordinateSliceIsLSmoothOnOfBlockLipschitz (hproblem := hproblem) (i := i) (M := M) (x := x) (h_block_gradient_lipschitz := h_block_gradient_lipschitz)
  | solve | apply _root_.IsBlockProximalGradientProblem.blockCoordinateSliceIsLSmoothOnOfBlockLipschitz <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.blockCoordinateSliceIsLSmoothOnOfBlockLipschitz <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_1

theorem recovered_2
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (i : ι) [ProperSpace (Ei i)] (M : PosReal)
    (x : effective_domain (separableSum g)) :
    let x' : (j : ι) → Ei j := x
    let xPlus := T[M; hproblem] x' i
    inner ℝ (block_gradient i x') (xPlus - x' i) ≤
      -(M : ℝ) * ‖xPlus - x' i‖ ^ (2 : ℕ) +
        (g i (x' i)).toReal - (g i xPlus).toReal := by
  first
  | exact _root_.IsBlockProximalGradientProblem.proxPointLinearTermLeToReal
  | exact _root_.IsBlockProximalGradientProblem.proxPointLinearTermLeToReal (hproblem := hproblem) (i := i) (M := M) (x := x)
  | solve | apply _root_.IsBlockProximalGradientProblem.proxPointLinearTermLeToReal <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.proxPointLinearTermLeToReal <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_2

theorem recovered_3
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    {x : (i : ι) → Ei i} (hx : x ∈ effective_domain (separableSum g)) :
    separableSum g x = ((((∑ j, (g j (x j)).toReal : ℝ)) : ℝ) : EReal) := by
  first
  | exact _root_.IsBlockProximalGradientProblem.separableSumEqCoeToRealSum
  | exact _root_.IsBlockProximalGradientProblem.separableSumEqCoeToRealSum (hproblem := hproblem) (x := x) (hx := hx)
  | solve | apply _root_.IsBlockProximalGradientProblem.separableSumEqCoeToRealSum <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.separableSumEqCoeToRealSum <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_3

theorem recovered_4
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    {i : ι} {x : (j : ι) → Ei j} {yi : Ei i} {c : ℝ}
    (hxg : x ∈ effective_domain (separableSum g))
    (hyg : block_coordinate_update x i (yi - x i) ∈ effective_domain (separableSum g))
    (hx : x ∈ interior (effective_domain f))
    (hy : block_coordinate_update x i (yi - x i) ∈ interior (effective_domain f))
    (hreal :
      c + (f (block_coordinate_update x i (yi - x i))).toReal + (g i yi).toReal ≤
        (f x).toReal + (g i (x i)).toReal) :
    (((c : ℝ) : EReal)) + F (block_coordinate_update x i (yi - x i)) ≤ F x := by
  first
  | exact _root_.IsBlockProximalGradientProblem.fullObjectiveSufficientDecreaseOfActiveRealInequality
  | exact _root_.IsBlockProximalGradientProblem.fullObjectiveSufficientDecreaseOfActiveRealInequality (hproblem := hproblem) (i := i) (x := x) (yi := yi) (c := c) (hxg := hxg) (hyg := hyg) (hx := hx) (hy := hy) (hreal := hreal)
  | solve | apply _root_.IsBlockProximalGradientProblem.fullObjectiveSufficientDecreaseOfActiveRealInequality <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.fullObjectiveSufficientDecreaseOfActiveRealInequality <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_4

theorem recovered_5
    (hproblem : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li)
    (hf_effective_domain_convex : Convex ℝ (effective_domain f))
    (i : ι) [ProperSpace (Ei i)] (M : PosReal)
    (h_block_gradient_lipschitz :
      ∀ (x : (i : ι) → Ei i) (d : Ei i)
        (_ : x ∈ interior (effective_domain f))
        (_ : block_coordinate_update x i d ∈ interior (effective_domain f)),
          ‖block_gradient i x - block_gradient i (block_coordinate_update x i d)‖ ≤
            (M : ℝ) * ‖d‖)
    (x : effective_domain (separableSum g)) :
    let x' : (j : ι) → Ei j := x
    let xPlus := block_coordinate_update x' i (T[M; hproblem] x' i - x' i)
    F x' - F xPlus ≥
      ((((1 : ℝ) / (2 * (M : ℝ))) *
          ‖G[M; hproblem] x' i‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz
  | exact _root_.IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz (hproblem := hproblem) (hf_effective_domain_convex := hf_effective_domain_convex) (i := i) (M := M) (h_block_gradient_lipschitz := h_block_gradient_lipschitz) (x := x)
  | solve | apply _root_.IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz <;> assumption
  | solve | symm; apply _root_.IsBlockProximalGradientProblem.block_partial_gradient_sufficient_decrease_of_block_lipschitz <;> assumption

#print axioms IsBlockProximalGradientProblem.recovered_5
end IsBlockProximalGradientProblem

namespace BlockProximalGradientAssumptions

variable {f : ((i : ι) → Ei i) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable {XStar : Set ((i : ι) → Ei i)} {FOpt : ℝ}
variable {Lf : NNReal} {Li : (i : ι) → PosReal}

local notation "F" => composite_model_objective f (separableSum g)

                                                                                             
                                                              

theorem recovered_6
    (hproblem : BlockProximalGradientAssumptions f g block_gradient XStar FOpt Lf Li)
    (i : ι) [ProperSpace (Ei i)] (x : effective_domain (separableSum g)) :
    let hcore : IsBlockProximalGradientProblem f g block_gradient XStar FOpt Li :=
      hproblem.toIsBlockProximalGradientProblem;
    let x' : (j : ι) → Ei j := x
    let xPlus := block_coordinate_update x' i (T[Li i; hcore] x' i - x' i)
    F x' - F xPlus ≥
      ((((1 : ℝ) / (2 * (Li i : ℝ))) *
          ‖G[Li i; hcore] x' i‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.BlockProximalGradientAssumptions.block_partial_gradient_sufficient_decrease
  | exact _root_.BlockProximalGradientAssumptions.block_partial_gradient_sufficient_decrease (hproblem := hproblem) (i := i) (x := x)
  | solve | apply _root_.BlockProximalGradientAssumptions.block_partial_gradient_sufficient_decrease <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.block_partial_gradient_sufficient_decrease <;> assumption

#print axioms BlockProximalGradientAssumptions.recovered_6
end BlockProximalGradientAssumptions

end


end


end Recovery_F_f756b00d7fab3845029bbd5a
