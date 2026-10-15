import Lean
import Mathlib
import Analysis2_Tao_2022.Chap02.section03
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_6df0807128b7de7758c411b8



section Chap02
section Section03

/-  Theorem 2.5: [Continuous maps preserve compactness] If `f : X → Y` is continuous between metric
spaces and `K ⊆ X` is compact, then the image `f '' K` is compact. -/

theorem recovered_0 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {K : Set X} (hK : IsCompact K) :
    IsCompact (f '' K) := by
  first
  | exact _root_.IsCompact.image
  | solve | apply _root_.IsCompact.image <;> assumption

#print axioms recovered_0

lemma recovered_1 {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) : ∃ M : ℝ, ∀ x : X, |f x| ≤ M := by
  first
  | exact _root_.helperForProposition_2_15_abs_bound
  | solve | apply _root_.helperForProposition_2_15_abs_bound <;> assumption

#print axioms recovered_1

lemma recovered_2 {X : Type*} [MetricSpace X]
    [CompactSpace X] {f : X → ℝ} (hf : Continuous f) (hne : Nonempty X) :
    ∃ x_max x_min : X, (∀ x : X, f x ≤ f x_max) ∧ (∀ x : X, f x_min ≤ f x) := by
  first
  | exact _root_.helperForProposition_2_15_exists_argmax_argmin
  | solve | apply _root_.helperForProposition_2_15_exists_argmax_argmin <;> assumption

#print axioms recovered_2

theorem recovered_3 {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → ℝ}
    (hf : Continuous f) :
    (∃ M : ℝ, ∀ x : X, |f x| ≤ M) ∧
      (Nonempty X → ∃ x_max x_min : X, (∀ x : X, f x ≤ f x_max) ∧
        (∀ x : X, f x_min ≤ f x)) := by
  first
  | exact _root_.maximum_principle
  | solve | apply _root_.maximum_principle <;> assumption

#print axioms recovered_3

abbrev recovered_4 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  UniformContinuous f

/-  The predicate `IsUniformlyContinuous` coincides with mathlib's `UniformContinuous`. -/

example : @recovered_4 = @_root_.IsUniformlyContinuous := rfl
#print axioms recovered_4

lemma recovered_5 {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) : IsUniformlyContinuous f ↔ UniformContinuous f := by
  first
  | exact _root_.isUniformlyContinuous_iff_uniformContinuous
  | solve | apply _root_.isUniformlyContinuous_iff_uniformContinuous <;> assumption

#print axioms recovered_5

theorem recovered_6 {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] [CompactSpace X] {f : X → Y} :
    Continuous f ↔ IsUniformlyContinuous f := by
  first
  | exact _root_.continuous_iff_uniformlyContinuous_of_compact
  | solve | apply _root_.continuous_iff_uniformlyContinuous_of_compact <;> assumption

#print axioms recovered_6

theorem recovered_7 {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {f : X → Y} {g : Y → Z} (hf : IsUniformlyContinuous f)
    (hg : IsUniformlyContinuous g) : IsUniformlyContinuous (g ∘ f) := by
  first
  | exact _root_.uniformlyContinuous_comp
  | solve | apply _root_.uniformlyContinuous_comp <;> assumption

#print axioms recovered_7

lemma recovered_8 (a b c d : ℝ) :
    dist (!₂[a,b] : EuclideanSpace ℝ (Fin 2)) !₂[c,d] ≤ dist a c + dist b d := by
  first
  | exact _root_.helperForProposition_2_17_dist_finTwo_pair_le_add
  | solve | apply _root_.helperForProposition_2_17_dist_finTwo_pair_le_add <;> assumption

#print axioms recovered_8

lemma recovered_9 {X : Type*} [MetricSpace X]
    {f g : X → ℝ} (x y : X) :
    dist (!₂[f x, g x] : EuclideanSpace ℝ (Fin 2)) !₂[f y, g y]
      ≤ dist (f x) (f y) + dist (g x) (g y) := by
  first
  | exact _root_.helperForProposition_2_17_dist_pair_le_add_coords
  | solve | apply _root_.helperForProposition_2_17_dist_pair_le_add_coords <;> assumption

#print axioms recovered_9

theorem recovered_10 {X : Type*} [MetricSpace X] {f g : X → ℝ}
    (hf : IsUniformlyContinuous f) (hg : IsUniformlyContinuous g) :
    IsUniformlyContinuous
      (fun x : X => !₂[f x, g x] : X → EuclideanSpace ℝ (Fin 2)) := by
  first
  | exact _root_.uniformlyContinuous_pair
  | solve | apply _root_.uniformlyContinuous_pair <;> assumption

#print axioms recovered_10

def recovered_11 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 + p 1

/-  The map `s(x,y)=x-y` on `ℝ²`, viewed as `EuclideanSpace ℝ (Fin 2)`. -/

example : @recovered_11 = @_root_.coordAdd := rfl
#print axioms recovered_11

def recovered_12 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 - p 1

/-  The map `m(x,y)=x*y` on `ℝ²`, viewed as `EuclideanSpace ℝ (Fin 2)`. -/

example : @recovered_12 = @_root_.coordSub := rfl
#print axioms recovered_12

def recovered_13 : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => p 0 * p 1

/-  Helper for Proposition 2.18: each coordinate distance is bounded by the Euclidean distance. -/

example : @recovered_13 = @_root_.coordMul := rfl
#print axioms recovered_13

lemma recovered_14
    (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (p 0) (q 0) ≤ dist p q ∧ dist (p 1) (q 1) ≤ dist p q := by
  first
  | exact _root_.helperForProposition_2_18_dist_coord0_coord1_le_dist
  | solve | apply _root_.helperForProposition_2_18_dist_coord0_coord1_le_dist <;> assumption

#print axioms recovered_14

lemma recovered_15 :
    IsUniformlyContinuous coordAdd := by
  first
  | exact _root_.helperForProposition_2_18_uniformlyContinuous_coordAdd
  | solve | apply _root_.helperForProposition_2_18_uniformlyContinuous_coordAdd <;> assumption

#print axioms recovered_15

lemma recovered_16 :
    IsUniformlyContinuous coordSub := by
  first
  | exact _root_.helperForProposition_2_18_uniformlyContinuous_coordSub
  | solve | apply _root_.helperForProposition_2_18_uniformlyContinuous_coordSub <;> assumption

#print axioms recovered_16

lemma recovered_17 :
    ¬ IsUniformlyContinuous coordMul := by
  first
  | exact _root_.helperForProposition_2_18_not_uniformlyContinuous_coordMul
  | solve | apply _root_.helperForProposition_2_18_not_uniformlyContinuous_coordMul <;> assumption

#print axioms recovered_17

lemma recovered_18 :
    IsUniformlyContinuous coordAdd ∧ IsUniformlyContinuous coordSub ∧
      ¬ IsUniformlyContinuous coordMul := by
  first
  | exact _root_.uniformlyContinuous_add_sub_not_mul
  | solve | apply _root_.uniformlyContinuous_add_sub_not_mul <;> assumption

#print axioms recovered_18

theorem recovered_19 {X : Type*} [MetricSpace X] {f g : X → ℝ}
    (hf : IsUniformlyContinuous f) (hg : IsUniformlyContinuous g) :
    IsUniformlyContinuous (f + g) ∧ IsUniformlyContinuous (f - g) := by
  first
  | exact _root_.uniformlyContinuous_add_sub
  | solve | apply _root_.uniformlyContinuous_add_sub <;> assumption

#print axioms recovered_19
end Section03
end Chap02



end Recovery_F_6df0807128b7de7758c411b8
