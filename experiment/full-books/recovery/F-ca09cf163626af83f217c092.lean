import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_4
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import ReasLib.Analysis.Matrix.QuadraticAffine
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_ca09cf163626af83f217c092



                                                                               

open Matrix

universe u

noncomputable section

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local notation "E" => ι → ℝ

                                                                      
                                                                                           
                                                                                        
                                                                                                 
       

                                                                                              
                                                                                                  

                                 
                                                                                   
               

def recovered_0 (A : Matrix ι ι ℝ) (b : E) (c : ℝ) : E → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * dotProduct x (A *ᵥ x) + dotProduct b x + c


example : @recovered_0 = (by first | exact @_root_.quadratic_affine_function | (apply _root_.quadratic_affine_function <;> assumption) | (intros; apply _root_.quadratic_affine_function <;> assumption)) := rfl
#print axioms recovered_0
end

section

variable {ι : Type u} [Fintype ι]

local notation "E" => ι → ℝ

                                                             
                               

@[simp] theorem recovered_1 (A : Matrix ι ι ℝ) (b x : E) (c : ℝ) :
    quadratic_affine_function A b c x =
      (1 / 2 : ℝ) * dotProduct x (A *ᵥ x) + dotProduct b x + c := by
  first
  | exact _root_.quadratic_affine_function_apply
  | exact _root_.quadratic_affine_function_apply (A := A) (b := b) (x := x) (c := c)
  | solve | apply _root_.quadratic_affine_function_apply <;> assumption
  | solve | symm; apply _root_.quadratic_affine_function_apply <;> assumption

#print axioms recovered_1

lemma recovered_2 (A : Matrix ι ι ℝ) (b y x : E) (c : ℝ) :
    dotProduct y x - quadratic_affine_function A b c x =
      (-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c := by
  first
  | exact _root_.quadraticAffineObjective_rewrite
  | exact _root_.quadraticAffineObjective_rewrite (A := A) (b := b) (y := y) (x := x) (c := c)
  | solve | apply _root_.quadraticAffineObjective_rewrite <;> assumption
  | solve | symm; apply _root_.quadraticAffineObjective_rewrite <;> assumption

#print axioms recovered_2

lemma recovered_3
    (A : Matrix ι ι ℝ) (hHerm : A.IsHermitian) (u v : E) :
    dotProduct u (A *ᵥ v) = dotProduct (A *ᵥ u) v := by
  first
  | exact _root_.dotProduct_mulVec_swap_of_isHermitian
  | exact _root_.dotProduct_mulVec_swap_of_isHermitian (A := A) (hHerm := hHerm) (u := u) (v := v)
  | solve | apply _root_.dotProduct_mulVec_swap_of_isHermitian <;> assumption
  | solve | symm; apply _root_.dotProduct_mulVec_swap_of_isHermitian <;> assumption

#print axioms recovered_3

lemma recovered_4 (φ : E → ℝ) (x : E) :
    sSup (Set.range fun z : E ↦ ((φ z : ℝ) : EReal)) = (φ x : EReal) ↔
      IsMaxOn φ Set.univ x := by
  first
  | exact _root_.ereal_sSup_coe_range_eq_iff_isMaxOn
  | exact _root_.ereal_sSup_coe_range_eq_iff_isMaxOn (φ := φ) (x := x)
  | solve | apply _root_.ereal_sSup_coe_range_eq_iff_isMaxOn <;> assumption
  | solve | symm; apply _root_.ereal_sSup_coe_range_eq_iff_isMaxOn <;> assumption

#print axioms recovered_4
end

section

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

local notation "E" => ι → ℝ

                                                                                              
                                                            

lemma recovered_5
    (A : Matrix ι ι ℝ) (b y : E) (c : ℝ) (xStar x : E)
    (hHerm : A.IsHermitian) (hxStar : A *ᵥ xStar = y - b) :
    (-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c =
      ((-(1 / 2 : ℝ)) * dotProduct xStar (A *ᵥ xStar) - dotProduct (b - y) xStar - c) -
        (1 / 2 : ℝ) * dotProduct (x - xStar) (A *ᵥ (x - xStar)) := by
  first
  | exact _root_.rewrittenQuadraticObjective_completeSquare
  | exact _root_.rewrittenQuadraticObjective_completeSquare (A := A) (b := b) (y := y) (c := c) (xStar := xStar) (x := x) (hHerm := hHerm) (hxStar := hxStar)
  | solve | apply _root_.rewrittenQuadraticObjective_completeSquare <;> assumption
  | solve | symm; apply _root_.rewrittenQuadraticObjective_completeSquare <;> assumption

#print axioms recovered_5

lemma recovered_6
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (b y : E) (c : ℝ) :
    IsGreatest
      (Set.range fun z : E ↦
        (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c)
      ((-(1 / 2 : ℝ)) * dotProduct (A⁻¹ *ᵥ (y - b)) (A *ᵥ (A⁻¹ *ᵥ (y - b))) -
        dotProduct (b - y) (A⁻¹ *ᵥ (y - b)) - c) := by
  first
  | exact _root_.rewrittenQuadraticObjective_isGreatest_of_posDef
  | exact _root_.rewrittenQuadraticObjective_isGreatest_of_posDef (A := A) (hA := hA) (b := b) (y := y) (c := c)
  | solve | apply _root_.rewrittenQuadraticObjective_isGreatest_of_posDef <;> assumption
  | solve | symm; apply _root_.rewrittenQuadraticObjective_isGreatest_of_posDef <;> assumption

#print axioms recovered_6

theorem recovered_7 (A : Matrix ι ι ℝ)
    (b y : E) (c : ℝ) :
    conjugate_function (fun x : E ↦ (quadratic_affine_function A b c x : EReal))
        (dotProductEquiv ℝ ι y) =
      sSup (Set.range fun x : E ↦
        ((dotProduct y x - quadratic_affine_function A b c x : ℝ) : EReal)) := by
  first
  | exact _root_.quadratic_affine_function_conjugate_apply
  | exact _root_.quadratic_affine_function_conjugate_apply (A := A) (b := b) (y := y) (c := c)
  | solve | apply _root_.quadratic_affine_function_conjugate_apply <;> assumption
  | solve | symm; apply _root_.quadratic_affine_function_conjugate_apply <;> assumption

#print axioms recovered_7

theorem recovered_8 (A : Matrix ι ι ℝ)
    (b y : E) (c : ℝ) :
    conjugate_function (fun x : E ↦ (quadratic_affine_function A b c x : EReal))
        (dotProductEquiv ℝ ι y) =
      sSup (Set.range fun x : E ↦
        (((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c : ℝ) :
          EReal)) := by
  first
  | exact _root_.quadratic_affine_function_conjugate_apply_rewrite
  | exact _root_.quadratic_affine_function_conjugate_apply_rewrite (A := A) (b := b) (y := y) (c := c)
  | solve | apply _root_.quadratic_affine_function_conjugate_apply_rewrite <;> assumption
  | solve | symm; apply _root_.quadratic_affine_function_conjugate_apply_rewrite <;> assumption

#print axioms recovered_8

theorem recovered_9
    (A : Matrix ι ι ℝ) (b y : E) (c : ℝ) (x : E) :
    conjugate_function (fun z : E ↦ (quadratic_affine_function A b c z : EReal))
        (dotProductEquiv ℝ ι y) =
      (((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c : ℝ) : EReal) ↔
      IsMaxOn
        (fun z : E ↦
          (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c)
        Set.univ x := by
  first
  | exact _root_.quadratic_affine_function_conjugate_eq_iff_isMaxOn
  | exact _root_.quadratic_affine_function_conjugate_eq_iff_isMaxOn (A := A) (b := b) (y := y) (c := c) (x := x)
  | solve | apply _root_.quadratic_affine_function_conjugate_eq_iff_isMaxOn <;> assumption
  | solve | symm; apply _root_.quadratic_affine_function_conjugate_eq_iff_isMaxOn <;> assumption

#print axioms recovered_9

theorem recovered_10
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (b y : E) (c : ℝ) :
    ∃ x : E,
      conjugate_function (fun z : E ↦ (quadratic_affine_function A b c z : EReal))
          (dotProductEquiv ℝ ι y) =
        (((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c : ℝ) : EReal) ∧
      IsGreatest
        (Set.range fun z : E ↦
          (-(1 / 2 : ℝ)) * dotProduct z (A *ᵥ z) - dotProduct (b - y) z - c)
        ((-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c) := by
  first
  | exact _root_.quadratic_affine_function_conjugate_attainsMaximum
  | exact _root_.quadratic_affine_function_conjugate_attainsMaximum (A := A) (hA := hA) (b := b) (y := y) (c := c)
  | solve | apply _root_.quadratic_affine_function_conjugate_attainsMaximum <;> assumption
  | solve | symm; apply _root_.quadratic_affine_function_conjugate_attainsMaximum <;> assumption

#print axioms recovered_10
end


end


end Recovery_F_ca09cf163626af83f217c092
