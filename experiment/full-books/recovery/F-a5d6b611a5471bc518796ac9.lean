import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_15
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_1
import ReasLib.Analysis.InnerProductSpace.AffineAdjoint
import ReasLib.Analysis.Optimization.AffineProximal
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a5d6b611a5471bc518796ac9





                                                                               

noncomputable section

universe u v

open scoped InnerProduct Pointwise

section

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {W : Type v} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

                                                                                              
                                           

                                                                         
                                                                                              
                                                                        
                                                                                           
                                                                                               
                                                                             

                                                                                                 
                                                                                     
                                                                                                 
                                                                                       
                                                                                          
                                                                                                 
                         

                                                                                       
                                                                                   
                                                                                             
                                                                                                 
                                                                                                 
                                                                                              
                           
                                                                                                 

lemma recovered_0
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W) :
    φ (x + (α⁻¹ • φ.contLinear†) (z - φ x)) = z := by
  first
  | exact _root_.affine_correction_apply
  | exact _root_.affine_correction_apply (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x) (z := z)
  | solve | apply _root_.affine_correction_apply <;> assumption
  | solve | symm; apply _root_.affine_correction_apply <;> assumption

#print axioms recovered_0

lemma recovered_1
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (y : W) :
    ‖((α⁻¹ • φ.contLinear†) y)‖ ^ (2 : ℕ) = α⁻¹ * ‖y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.adjoint_correction_norm_sq
  | exact _root_.adjoint_correction_norm_sq (φ := φ) (α := α) (hα := hα) (hφ := hφ) (y := y)
  | solve | apply _root_.adjoint_correction_norm_sq <;> assumption
  | solve | symm; apply _root_.adjoint_correction_norm_sq <;> assumption

#print axioms recovered_1

lemma recovered_2
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V) :
    ‖u - x‖ ^ (2 : ℕ) =
      ‖((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) +
        ‖u - x - ((α⁻¹ • φ.contLinear†) (φ u - φ x))‖ ^ (2 : ℕ) := by
  first
  | exact _root_.affine_fiber_norm_sq_split
  | exact _root_.affine_fiber_norm_sq_split (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x) (u := u)
  | solve | apply _root_.affine_fiber_norm_sq_split <;> assumption
  | solve | symm; apply _root_.affine_fiber_norm_sq_split <;> assumption

#print axioms recovered_2

lemma recovered_3
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W) :
    ((((1 / 2 : ℝ) * ‖z - φ x‖ ^ (2 : ℕ)) : ℝ) : EReal) =
      (α : EReal) *
        (((((1 / 2 : ℝ) * ‖(α⁻¹ • φ.contLinear†) (z - φ x)‖ ^ (2 : ℕ)) : ℝ)) : EReal) := by
  first
  | exact _root_.scaled_quadratic_on_affine_correction
  | exact _root_.scaled_quadratic_on_affine_correction (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x) (z := z)
  | solve | apply _root_.scaled_quadratic_on_affine_correction <;> assumption
  | solve | symm; apply _root_.scaled_quadratic_on_affine_correction <;> assumption

#print axioms recovered_3

lemma recovered_4
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) (z : W) :
    proximal_objective ((α : EReal) • g) (φ x) z =
      (α : EReal) * proximal_objective (g ∘ φ) x
        (x + (α⁻¹ • φ.contLinear†) (z - φ x)) := by
  first
  | exact _root_.scaled_objective_on_correction
  | exact _root_.scaled_objective_on_correction (g := g) (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x) (z := z)
  | solve | apply _root_.scaled_objective_on_correction <;> assumption
  | solve | symm; apply _root_.scaled_objective_on_correction <;> assumption

#print axioms recovered_4

lemma recovered_5
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V) :
    proximal_objective ((α : EReal) • g) (φ x) (φ u) ≤
      (α : EReal) * proximal_objective (g ∘ φ) x u := by
  first
  | exact _root_.scaled_objective_le_along_fiber
  | exact _root_.scaled_objective_le_along_fiber (g := g) (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x) (u := u)
  | solve | apply _root_.scaled_objective_le_along_fiber <;> assumption
  | solve | symm; apply _root_.scaled_objective_le_along_fiber <;> assumption

#print axioms recovered_5

lemma recovered_6
    (g : W → EReal) (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V)
    (hu : u ∈ prox[g ∘ φ] x) :
    φ u ∈ prox[(α : EReal) • g] (φ x) := by
  first
  | exact _root_.pullback_minimizer_maps_to_scaled_minimizer
  | exact _root_.pullback_minimizer_maps_to_scaled_minimizer (g := g) (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.pullback_minimizer_maps_to_scaled_minimizer <;> assumption
  | solve | symm; apply _root_.pullback_minimizer_maps_to_scaled_minimizer <;> assumption

#print axioms recovered_6

lemma recovered_7
    (g : W → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x u : V)
    (hu : u ∈ prox[g ∘ φ] x) :
    u = x + (α⁻¹ • φ.contLinear†) (φ u - φ x) := by
  first
  | exact _root_.pullback_minimizer_eq_affine_correction
  | exact _root_.pullback_minimizer_eq_affine_correction (g := g) (hg_proper := hg_proper) (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x) (u := u) (hu := hu)
  | solve | apply _root_.pullback_minimizer_eq_affine_correction <;> assumption
  | solve | symm; apply _root_.pullback_minimizer_eq_affine_correction <;> assumption

#print axioms recovered_7

theorem recovered_8
    (g : W → EReal) (hg_proper : IsProperExtendedRealFunction g)
    (φ : V →ᴬ[ℝ] W) (α : ℝ) (hα : 0 < α)
    (hφ : φ.contLinear ∘L φ.contLinear† = α • 1) (x : V) :
    prox[g ∘ φ] x =
      (fun z ↦ x + (α⁻¹ • φ.contLinear†) (z - φ x)) ''
        prox[(α : EReal) • g] (φ x) := by
  first
  | exact _root_.proximal_mapping_precompose_continuousAffineMap
  | exact _root_.proximal_mapping_precompose_continuousAffineMap (g := g) (hg_proper := hg_proper) (φ := φ) (α := α) (hα := hα) (hφ := hφ) (x := x)
  | solve | apply _root_.proximal_mapping_precompose_continuousAffineMap <;> assumption
  | solve | symm; apply _root_.proximal_mapping_precompose_continuousAffineMap <;> assumption

#print axioms recovered_8
end


end


end Recovery_F_a5d6b611a5471bc518796ac9
