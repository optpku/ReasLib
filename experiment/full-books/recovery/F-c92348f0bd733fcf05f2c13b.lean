import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Theorem_11_2
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Definition_10_5
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_4
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_c92348f0bd733fcf05f2c13b





                                                                               

noncomputable section

universe u v

open scoped Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable {f : ((j : ι) → Ei j) → EReal} {g : (i : ι) → Ei i → EReal}
variable {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
variable
    (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
    (hg_closed : ∀ i, LowerSemicontinuous (g i))
    (hg_convex : ∀ i, is_convex_function (g i))

set_option quotPrecheck false in
local notation "BlockSpace" => (j : ι) → Ei j

                                                                                              
                                                                                                
                                                                                              
                                                                                              
                                                                                    
                                

section

variable (i : ι) [ProperSpace (Ei i)]


local instance : IsProperExtendedRealFunction (g i) :=
  hg_proper i


local instance : Fact (LowerSemicontinuous (g i)) :=
  ⟨hg_closed i⟩


local instance : Fact (is_convex_function (g i)) :=
  ⟨hg_convex i⟩

                                                                                           
                                                                                       
                                       

lemma recovered_3
    (x : BlockSpace)
    (hblock : HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0) :
    HasGradientAt
      (fun y : Ei i ↦ block_coordinate_slice f x i (y - x i))
      (block_gradient i x)
      (x i) := by
  first
  | exact _root_.translated_block_coordinate_slice_hasGradientAt
  | exact _root_.translated_block_coordinate_slice_hasGradientAt (x := x) (hblock := hblock)
  | solve | apply _root_.translated_block_coordinate_slice_hasGradientAt <;> assumption
  | solve | symm; apply _root_.translated_block_coordinate_slice_hasGradientAt <;> assumption

#print axioms recovered_3

lemma recovered_4
    (L : PosReal) (x : BlockSpace) :
    prox[((((1 / L : PosReal) : EReal) • g i))]
      (x i - (1 / L : ℝ) • block_gradient i x) =
        {T[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i} := by
  first
  | exact _root_.block_partial_prox_grad_point_eq_prox_singleton
  | exact _root_.block_partial_prox_grad_point_eq_prox_singleton (L := L) (x := x)
  | solve | apply _root_.block_partial_prox_grad_point_eq_prox_singleton <;> assumption
  | solve | symm; apply _root_.block_partial_prox_grad_point_eq_prox_singleton <;> assumption

#print axioms recovered_4

lemma recovered_5
    [IsProperExtendedRealFunction (g i)]
    [Fact (LowerSemicontinuous (g i))]
    [Fact (is_convex_function (g i))]
    (L : PosReal) (x : BlockSpace)
    (hblock : HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0) :
    T[L; (fun y : Ei i ↦ block_coordinate_slice f x i (y - x i)), g i] (x i) =
      T[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i := by
  first
  | exact _root_.BlockProximalGradientAssumptions.translated_prox_point_eq_block_prox_point
  | exact _root_.BlockProximalGradientAssumptions.translated_prox_point_eq_block_prox_point (L := L) (x := x) (hblock := hblock)
  | solve | apply _root_.BlockProximalGradientAssumptions.translated_prox_point_eq_block_prox_point <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.translated_prox_point_eq_block_prox_point <;> assumption

#print axioms recovered_5

lemma recovered_6
    [IsProperExtendedRealFunction (g i)]
    [Fact (LowerSemicontinuous (g i))]
    [Fact (is_convex_function (g i))]
    (L : PosReal) (x : BlockSpace)
    (hblock : HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0) :
    G[L; (fun y : Ei i ↦ block_coordinate_slice f x i (y - x i)), g i] (x i) =
      G[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i := by
  first
  | exact _root_.BlockProximalGradientAssumptions.translated_gradient_mapping_eq_block_mapping
  | exact _root_.BlockProximalGradientAssumptions.translated_gradient_mapping_eq_block_mapping (L := L) (x := x) (hblock := hblock)
  | solve | apply _root_.BlockProximalGradientAssumptions.translated_gradient_mapping_eq_block_mapping <;> assumption
  | solve | symm; apply _root_.BlockProximalGradientAssumptions.translated_gradient_mapping_eq_block_mapping <;> assumption

#print axioms recovered_6

lemma recovered_7
    (L : PosReal) (x : BlockSpace) :
    T[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i =
      x i - (1 / (L : ℝ)) • G[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i := by
  first
  | exact _root_.block_partial_prox_grad_point_eq_sub_gradient_mapping
  | exact _root_.block_partial_prox_grad_point_eq_sub_gradient_mapping (L := L) (x := x)
  | solve | apply _root_.block_partial_prox_grad_point_eq_sub_gradient_mapping <;> assumption
  | solve | symm; apply _root_.block_partial_prox_grad_point_eq_sub_gradient_mapping <;> assumption

#print axioms recovered_7

lemma recovered_8
    (L : PosReal) (x : BlockSpace) :
    T[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i ∈ effective_domain (g i) ∧
      ∀ y ∈ effective_domain (g i),
        inner ℝ
            (G[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i - block_gradient i x)
            (y - T[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i) ≤
          (g i y).toReal -
            (g i (T[L; g, block_gradient, hg_proper, hg_closed, hg_convex] x i)).toReal := by
  first
  | exact _root_.block_partial_gradient_mapping_support_ineq_real
  | exact _root_.block_partial_gradient_mapping_support_ineq_real (L := L) (x := x)
  | solve | apply _root_.block_partial_gradient_mapping_support_ineq_real <;> assumption
  | solve | symm; apply _root_.block_partial_gradient_mapping_support_ineq_real <;> assumption

#print axioms recovered_8

lemma recovered_9
    (L₁ L₂ : PosReal) (x : BlockSpace) :
    (1 / (L₁ : ℝ)) *
          ‖G[L₁; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ ^ (2 : ℕ) +
        (1 / (L₂ : ℝ)) *
          ‖G[L₂; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ ^ (2 : ℕ) ≤
      ((1 / (L₁ : ℝ)) + (1 / (L₂ : ℝ))) *
        ‖G[L₁; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ *
        ‖G[L₂; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ := by
  first
  | exact _root_.block_partial_gradient_mapping_quadratic_bound
  | exact _root_.block_partial_gradient_mapping_quadratic_bound (L₁ := L₁) (L₂ := L₂) (x := x)
  | solve | apply _root_.block_partial_gradient_mapping_quadratic_bound <;> assumption
  | solve | symm; apply _root_.block_partial_gradient_mapping_quadratic_bound <;> assumption

#print axioms recovered_9

lemma recovered_10
    {L₁ L₂ : PosReal}
    (hL : L₂ ≤ L₁)
    (x : BlockSpace) :
    ‖G[L₂; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ ≤
        ‖G[L₁; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ ∧
      ‖G[L₁; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ / (L₁ : ℝ) ≤
        ‖G[L₂; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ / (L₂ : ℝ) := by
  first
  | exact _root_.block_partial_gradient_mapping_norm_ratio_bounds
  | exact _root_.block_partial_gradient_mapping_norm_ratio_bounds (L₁ := L₁) (L₂ := L₂) (hL := hL) (x := x)
  | solve | apply _root_.block_partial_gradient_mapping_norm_ratio_bounds <;> assumption
  | solve | symm; apply _root_.block_partial_gradient_mapping_norm_ratio_bounds <;> assumption

#print axioms recovered_10

theorem recovered_11
    (L₁ L₂ : PosReal) (hL : L₂ ≤ L₁) (x : BlockSpace)
    (hblock : HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0) :
    ‖G[L₂; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ ≤
      ‖G[L₁; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ := by
  first
  | exact _root_.block_partial_gradient_mapping_norm_monotone
  | exact _root_.block_partial_gradient_mapping_norm_monotone (L₁ := L₁) (L₂ := L₂) (hL := hL) (x := x) (hblock := hblock)
  | solve | apply _root_.block_partial_gradient_mapping_norm_monotone <;> assumption
  | solve | symm; apply _root_.block_partial_gradient_mapping_norm_monotone <;> assumption

#print axioms recovered_11

theorem recovered_12
    (L₁ L₂ : PosReal) (hL : L₂ ≤ L₁) (x : BlockSpace)
    (hblock : HasGradientAt (block_coordinate_slice f x i) (block_gradient i x) 0) :
    ‖G[L₁; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ / (L₁ : ℝ) ≤
      ‖G[L₂; g, block_gradient, hg_proper, hg_closed, hg_convex] x i‖ / (L₂ : ℝ) := by
  first
  | exact _root_.block_partial_gradient_mapping_norm_div_stepsize_antitone
  | exact _root_.block_partial_gradient_mapping_norm_div_stepsize_antitone (L₁ := L₁) (L₂ := L₂) (hL := hL) (x := x) (hblock := hblock)
  | solve | apply _root_.block_partial_gradient_mapping_norm_div_stepsize_antitone <;> assumption
  | solve | symm; apply _root_.block_partial_gradient_mapping_norm_div_stepsize_antitone <;> assumption

#print axioms recovered_12
end

end


end


end Recovery_F_c92348f0bd733fcf05f2c13b
