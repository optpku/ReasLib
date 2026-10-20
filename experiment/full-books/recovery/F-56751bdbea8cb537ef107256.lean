import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_8
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_7
import Mathlib.Data.List.TFAE
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_56751bdbea8cb537ef107256





                                                                               

universe u

open scoped Gradient

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                   
                                                                                            
                                        
                                                                                   
                                                                                      

                                                                                               
                                                                                            
                                                                                             
                                                                                          
                                                                  

section

variable [CompleteSpace E]

                                                         

def recovered_0 (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E,
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ)

                                                                                      

example : @recovered_0 = (by first | exact @_root_.quadratic_upper_model | (apply _root_.quadratic_upper_model <;> assumption) | (intros; apply _root_.quadratic_upper_model <;> assumption)) := rfl
#print axioms recovered_0

theorem quadratic_upper_model.recovered_1 {f : E → ℝ} {L : NNReal}
    (h : quadratic_upper_model f L) (x y : E) :
    f y ≤
      f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.quadratic_upper_model.apply
  | exact _root_.quadratic_upper_model.apply (f := f) (L := L) (h := h) (x := x) (y := y)
  | solve | apply _root_.quadratic_upper_model.apply <;> assumption
  | solve | symm; apply _root_.quadratic_upper_model.apply <;> assumption

#print axioms quadratic_upper_model.recovered_1

@[simp] theorem recovered_2 {f : E → ℝ} {L : NNReal} :
    quadratic_upper_model f L ↔
      ∀ x y : E,
        f y ≤
          f x + inner ℝ (∇ f x) (y - x) + ((L : ℝ) / 2) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.quadratic_upper_model_iff
  | exact _root_.quadratic_upper_model_iff (f := f) (L := L)
  | solve | apply _root_.quadratic_upper_model_iff <;> assumption
  | solve | symm; apply _root_.quadratic_upper_model_iff <;> assumption

#print axioms recovered_2

def recovered_3 (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E,
    f y ≥
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ)

                                                                                               

example : @recovered_3 = (by first | exact @_root_.gradient_quadratic_lower_bound | (apply _root_.gradient_quadratic_lower_bound <;> assumption) | (intros; apply _root_.gradient_quadratic_lower_bound <;> assumption)) := rfl
#print axioms recovered_3

theorem gradient_quadratic_lower_bound.recovered_4 {f : E → ℝ} {L : NNReal}
    (h : gradient_quadratic_lower_bound f L) (x y : E) :
    f y ≥
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.gradient_quadratic_lower_bound.apply
  | exact _root_.gradient_quadratic_lower_bound.apply (f := f) (L := L) (h := h) (x := x) (y := y)
  | solve | apply _root_.gradient_quadratic_lower_bound.apply <;> assumption
  | solve | symm; apply _root_.gradient_quadratic_lower_bound.apply <;> assumption

#print axioms gradient_quadratic_lower_bound.recovered_4

@[simp] theorem recovered_5 {f : E → ℝ} {L : NNReal} :
    gradient_quadratic_lower_bound f L ↔
      ∀ x y : E,
        f y ≥
          f x + inner ℝ (∇ f x) (y - x) +
            (1 / (2 * (L : ℝ))) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.gradient_quadratic_lower_bound_iff
  | exact _root_.gradient_quadratic_lower_bound_iff (f := f) (L := L)
  | solve | apply _root_.gradient_quadratic_lower_bound_iff <;> assumption
  | solve | symm; apply _root_.gradient_quadratic_lower_bound_iff <;> assumption

#print axioms recovered_5

def recovered_6 (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E,
    inner ℝ (∇ f x - ∇ f y) (x - y) ≥
      (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ)

                                                                                      

example : @recovered_6 = (by first | exact @_root_.gradient_cocoercive | (apply _root_.gradient_cocoercive <;> assumption) | (intros; apply _root_.gradient_cocoercive <;> assumption)) := rfl
#print axioms recovered_6

theorem gradient_cocoercive.recovered_7 {f : E → ℝ} {L : NNReal}
    (h : gradient_cocoercive f L) (x y : E) :
    inner ℝ (∇ f x - ∇ f y) (x - y) ≥
      (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.gradient_cocoercive.apply
  | exact _root_.gradient_cocoercive.apply (f := f) (L := L) (h := h) (x := x) (y := y)
  | solve | apply _root_.gradient_cocoercive.apply <;> assumption
  | solve | symm; apply _root_.gradient_cocoercive.apply <;> assumption

#print axioms gradient_cocoercive.recovered_7

@[simp] theorem recovered_8 {f : E → ℝ} {L : NNReal} :
    gradient_cocoercive f L ↔
      ∀ x y : E,
        inner ℝ (∇ f x - ∇ f y) (x - y) ≥
          (1 / (L : ℝ)) * ‖∇ f x - ∇ f y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.gradient_cocoercive_iff
  | exact _root_.gradient_cocoercive_iff (f := f) (L := L)
  | solve | apply _root_.gradient_cocoercive_iff <;> assumption
  | solve | symm; apply _root_.gradient_cocoercive_iff <;> assumption

#print axioms recovered_8
end

                                                                  

def recovered_9 (f : E → ℝ) (L : NNReal) : Prop :=
  ∀ x y : E, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
    f (t • x + (1 - t) • y) ≥
      t * f x + (1 - t) * f y -
        ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ)

                                                                                               
                                        

example : @recovered_9 = (by first | exact @_root_.convex_combination_quadratic_lower_bound | (apply _root_.convex_combination_quadratic_lower_bound <;> assumption) | (intros; apply _root_.convex_combination_quadratic_lower_bound <;> assumption)) := rfl
#print axioms recovered_9

theorem convex_combination_quadratic_lower_bound.recovered_10 {f : E → ℝ} {L : NNReal}
    (h : convex_combination_quadratic_lower_bound f L) (x y : E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    f (t • x + (1 - t) • y) ≥
      t * f x + (1 - t) * f y -
        ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.convex_combination_quadratic_lower_bound.apply
  | exact _root_.convex_combination_quadratic_lower_bound.apply (f := f) (L := L) (h := h) (x := x) (y := y) (t := t) (ht := ht)
  | solve | apply _root_.convex_combination_quadratic_lower_bound.apply <;> assumption
  | solve | symm; apply _root_.convex_combination_quadratic_lower_bound.apply <;> assumption

#print axioms convex_combination_quadratic_lower_bound.recovered_10

@[simp] theorem recovered_11 {f : E → ℝ} {L : NNReal} :
    convex_combination_quadratic_lower_bound f L ↔
      ∀ x y : E, ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        f (t • x + (1 - t) • y) ≥
          t * f x + (1 - t) * f y -
            ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) := by
  first
  | exact _root_.convex_combination_quadratic_lower_bound_iff
  | exact _root_.convex_combination_quadratic_lower_bound_iff (f := f) (L := L)
  | solve | apply _root_.convex_combination_quadratic_lower_bound_iff <;> assumption
  | solve | symm; apply _root_.convex_combination_quadratic_lower_bound_iff <;> assumption

#print axioms recovered_11
section

variable [CompleteSpace E]

                                                                                               
                         

lemma recovered_12
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f) :
    ∀ x y : E, f y ≥ f x + inner ℝ (∇ f x) (y - x) := by
  first
  | exact _root_.convexGradientFirstOrderLowerBound
  | exact _root_.convexGradientFirstOrderLowerBound (f := f) (hf_convex := hf_convex) (hf_diff := hf_diff)
  | solve | apply _root_.convexGradientFirstOrderLowerBound <;> assumption
  | solve | symm; apply _root_.convexGradientFirstOrderLowerBound <;> assumption

#print axioms recovered_12

lemma recovered_13 {L : NNReal} (x y : E) (t : ℝ) :
    ((L : ℝ) / 2) * ‖t • x + (1 - t) • y‖ ^ (2 : ℕ) +
      ((L : ℝ) / 2) * t * (1 - t) * ‖x - y‖ ^ (2 : ℕ) =
        t * (((L : ℝ) / 2) * ‖x‖ ^ (2 : ℕ)) + (1 - t) * (((L : ℝ) / 2) * ‖y‖ ^ (2 : ℕ)) := by
  first
  | exact _root_.scaledNormSqLineMapIdentity
  | exact _root_.scaledNormSqLineMapIdentity (L := L) (x := x) (y := y) (t := t)
  | solve | apply _root_.scaledNormSqLineMapIdentity <;> assumption
  | solve | symm; apply _root_.scaledNormSqLineMapIdentity <;> assumption

#print axioms recovered_13

lemma recovered_14 {L : NNReal} (x : E) :
    HasGradientAt (fun z : E ↦ ((L : ℝ) / 2) * ‖z‖ ^ (2 : ℕ)) ((L : ℝ) • x) x := by
  first
  | exact _root_.quadraticPotentialHasGradientAt
  | exact _root_.quadraticPotentialHasGradientAt (L := L) (x := x)
  | solve | apply _root_.quadraticPotentialHasGradientAt <;> assumption
  | solve | symm; apply _root_.quadraticPotentialHasGradientAt <;> assumption

#print axioms recovered_14

lemma recovered_15
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    quadratic_upper_model f L → gradient_quadratic_lower_bound f L := by
  first
  | exact _root_.gradientQuadraticLowerBound_of_quadraticUpperModel
  | exact _root_.gradientQuadraticLowerBound_of_quadraticUpperModel (f := f) (hf_convex := hf_convex) (hf_diff := hf_diff) (L := L) (hL := hL)
  | solve | apply _root_.gradientQuadraticLowerBound_of_quadraticUpperModel <;> assumption
  | solve | symm; apply _root_.gradientQuadraticLowerBound_of_quadraticUpperModel <;> assumption

#print axioms recovered_15

lemma recovered_16
    {f : E → ℝ} {L : NNReal} :
    gradient_quadratic_lower_bound f L → gradient_cocoercive f L := by
  first
  | exact _root_.gradientCocoercive_of_gradientQuadraticLowerBound
  | exact _root_.gradientCocoercive_of_gradientQuadraticLowerBound (f := f) (L := L)
  | solve | apply _root_.gradientCocoercive_of_gradientQuadraticLowerBound <;> assumption
  | solve | symm; apply _root_.gradientCocoercive_of_gradientQuadraticLowerBound <;> assumption

#print axioms recovered_16

lemma recovered_17
    {f : E → ℝ} (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    gradient_cocoercive f L → is_l_smooth_on f Set.univ L := by
  first
  | exact _root_.lSmooth_of_gradientCocoercive
  | exact _root_.lSmooth_of_gradientCocoercive (f := f) (hf_diff := hf_diff) (L := L) (hL := hL)
  | solve | apply _root_.lSmooth_of_gradientCocoercive <;> assumption
  | solve | symm; apply _root_.lSmooth_of_gradientCocoercive <;> assumption

#print axioms recovered_17

lemma recovered_18
    {f : E → ℝ} {L : NNReal} :
    quadratic_upper_model f L → convex_combination_quadratic_lower_bound f L := by
  first
  | exact _root_.convexCombinationLowerBound_of_quadraticUpperModel
  | exact _root_.convexCombinationLowerBound_of_quadraticUpperModel (f := f) (L := L)
  | solve | apply _root_.convexCombinationLowerBound_of_quadraticUpperModel <;> assumption
  | solve | symm; apply _root_.convexCombinationLowerBound_of_quadraticUpperModel <;> assumption

#print axioms recovered_18

lemma recovered_19
    {f : E → ℝ} {L : NNReal} :
    convex_combination_quadratic_lower_bound f L →
      ConvexOn ℝ Set.univ (fun z : E ↦ ((L : ℝ) / 2) * ‖z‖ ^ (2 : ℕ) - f z) := by
  first
  | exact _root_.quadraticPotentialSub_convexOn_of_convexCombinationLowerBound
  | exact _root_.quadraticPotentialSub_convexOn_of_convexCombinationLowerBound (f := f) (L := L)
  | solve | apply _root_.quadraticPotentialSub_convexOn_of_convexCombinationLowerBound <;> assumption
  | solve | symm; apply _root_.quadraticPotentialSub_convexOn_of_convexCombinationLowerBound <;> assumption

#print axioms recovered_19

lemma recovered_20
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_diff : Differentiable ℝ f)
    {L : NNReal} :
    convex_combination_quadratic_lower_bound f L → quadratic_upper_model f L := by
  first
  | exact _root_.quadraticUpperModel_of_convexCombinationLowerBound
  | exact _root_.quadraticUpperModel_of_convexCombinationLowerBound (f := f) (hf_diff := hf_diff) (L := L)
  | solve | apply _root_.quadraticUpperModel_of_convexCombinationLowerBound <;> assumption
  | solve | symm; apply _root_.quadraticUpperModel_of_convexCombinationLowerBound <;> assumption

#print axioms recovered_20

theorem recovered_21
    [FiniteDimensional ℝ E]
    (f : E → ℝ) (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    (L : NNReal) (hL : 0 < L) :
    List.TFAE
      [is_l_smooth_on f Set.univ L,
        quadratic_upper_model f L,
        gradient_quadratic_lower_bound f L,
        gradient_cocoercive f L,
        convex_combination_quadratic_lower_bound f L] := by
  first
  | exact _root_.convex_l_smooth_tfae
  | exact _root_.convex_l_smooth_tfae (f := f) (hf_convex := hf_convex) (hf_diff := hf_diff) (L := L) (hL := hL)
  | solve | apply _root_.convex_l_smooth_tfae <;> assumption
  | solve | symm; apply _root_.convex_l_smooth_tfae <;> assumption

#print axioms recovered_21

theorem recovered_22
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} :
    is_l_smooth_on f Set.univ L ↔ quadratic_upper_model f L := by
  first
  | exact _root_.convex_l_smooth_iff_quadratic_upper_model
  | exact _root_.convex_l_smooth_iff_quadratic_upper_model (f := f) (hf_convex := hf_convex) (hf_diff := hf_diff) (L := L)
  | solve | apply _root_.convex_l_smooth_iff_quadratic_upper_model <;> assumption
  | solve | symm; apply _root_.convex_l_smooth_iff_quadratic_upper_model <;> assumption

#print axioms recovered_22

theorem recovered_23
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    is_l_smooth_on f Set.univ L ↔ gradient_quadratic_lower_bound f L := by
  first
  | exact _root_.convex_l_smooth_iff_gradient_quadratic_lower_bound
  | exact _root_.convex_l_smooth_iff_gradient_quadratic_lower_bound (f := f) (hf_convex := hf_convex) (hf_diff := hf_diff) (L := L) (hL := hL)
  | solve | apply _root_.convex_l_smooth_iff_gradient_quadratic_lower_bound <;> assumption
  | solve | symm; apply _root_.convex_l_smooth_iff_gradient_quadratic_lower_bound <;> assumption

#print axioms recovered_23

theorem recovered_24
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    is_l_smooth_on f Set.univ L ↔ gradient_cocoercive f L := by
  first
  | exact _root_.convex_l_smooth_iff_gradient_cocoercive
  | exact _root_.convex_l_smooth_iff_gradient_cocoercive (f := f) (hf_convex := hf_convex) (hf_diff := hf_diff) (L := L) (hL := hL)
  | solve | apply _root_.convex_l_smooth_iff_gradient_cocoercive <;> assumption
  | solve | symm; apply _root_.convex_l_smooth_iff_gradient_cocoercive <;> assumption

#print axioms recovered_24

theorem recovered_25
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) (hf_diff : Differentiable ℝ f)
    {L : NNReal} (hL : 0 < L) :
    is_l_smooth_on f Set.univ L ↔ convex_combination_quadratic_lower_bound f L := by
  first
  | exact _root_.convex_l_smooth_iff_convex_combination_quadratic_lower_bound
  | exact _root_.convex_l_smooth_iff_convex_combination_quadratic_lower_bound (f := f) (hf_convex := hf_convex) (hf_diff := hf_diff) (L := L) (hL := hL)
  | solve | apply _root_.convex_l_smooth_iff_convex_combination_quadratic_lower_bound <;> assumption
  | solve | symm; apply _root_.convex_l_smooth_iff_convex_combination_quadratic_lower_bound <;> assumption

#print axioms recovered_25

theorem recovered_26
    [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf_convex : ConvexOn ℝ Set.univ f) {L : NNReal}
    (hf_smooth : is_l_smooth_on f Set.univ L) (hL : 0 < L) :
    gradient_cocoercive f L := by
  first
  | exact _root_.gradient_cocoercive_of_convex_l_smooth
  | exact _root_.gradient_cocoercive_of_convex_l_smooth (f := f) (hf_convex := hf_convex) (L := L) (hf_smooth := hf_smooth) (hL := hL)
  | solve | apply _root_.gradient_cocoercive_of_convex_l_smooth <;> assumption
  | solve | symm; apply _root_.gradient_cocoercive_of_convex_l_smooth <;> assumption

#print axioms recovered_26
end


end

end


end Recovery_F_56751bdbea8cb537ef107256
