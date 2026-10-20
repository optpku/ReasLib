import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_24
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_5
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_2
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Proposition_3_7_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_22
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_23
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Theorem_5_17
import Mathlib.Data.List.TFAE
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_73f98179c73dfe644f2ebffd













                                                                               

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

                                                                                         
                                                                                               
                                    

def recovered_0 (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
    f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal)

                                                                                        
                            

example : @recovered_0 = (by first | exact @_root_.subgradient_quadratic_lower_bound | (apply _root_.subgradient_quadratic_lower_bound <;> assumption) | (intros; apply _root_.subgradient_quadratic_lower_bound <;> assumption)) := rfl
#print axioms recovered_0
abbrev subgradient_quadratic_lower_bound (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
    f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal)

                                                                                        
                            

theorem subgradient_quadratic_lower_bound.recovered_1 {f : E → EReal} {σ : ℝ}
    (h : subgradient_quadratic_lower_bound f σ) (x : E) {g : Module.Dual ℝ E}
    (hg : g ∈ ∂f(x)) (y : E) (hy : y ∈ effective_domain f) :
    f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.subgradient_quadratic_lower_bound.apply
  | exact _root_.subgradient_quadratic_lower_bound.apply (f := f) (σ := σ) (h := h) (x := x) (g := g) (hg := hg) (y := y) (hy := hy)
  | solve | apply _root_.subgradient_quadratic_lower_bound.apply <;> assumption
  | solve | symm; apply _root_.subgradient_quadratic_lower_bound.apply <;> assumption

#print axioms subgradient_quadratic_lower_bound.recovered_1
alias «subgradient_quadratic_lower_bound».«apply» := subgradient_quadratic_lower_bound.recovered_1

@[simp] theorem recovered_2
    {f : E → EReal} {σ : ℝ} :
    subgradient_quadratic_lower_bound f σ ↔
      ∀ x : E, ∀ g ∈ ∂ f(x), ∀ y ∈ effective_domain f,
        f y ≥ f x + ((g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.subgradient_quadratic_lower_bound_iff
  | exact _root_.subgradient_quadratic_lower_bound_iff (f := f) (σ := σ)
  | solve | apply _root_.subgradient_quadratic_lower_bound_iff <;> assumption
  | solve | symm; apply _root_.subgradient_quadratic_lower_bound_iff <;> assumption

#print axioms recovered_2
alias «subgradient_quadratic_lower_bound_iff» := recovered_2

def recovered_3 (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x y : E, ∀ gₓ ∈ ∂ f(x), ∀ gᵧ ∈ ∂ f(y),
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ (gₓ - gᵧ) (x - y)

                                                                                    
                                             

example : @recovered_3 = (by first | exact @_root_.subdifferential_strong_monotonicity | (apply _root_.subdifferential_strong_monotonicity <;> assumption) | (intros; apply _root_.subdifferential_strong_monotonicity <;> assumption)) := rfl
#print axioms recovered_3
abbrev subdifferential_strong_monotonicity (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x y : E, ∀ gₓ ∈ ∂ f(x), ∀ gᵧ ∈ ∂ f(y),
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ (gₓ - gᵧ) (x - y)

                                                                                    
                                             

theorem subdifferential_strong_monotonicity.recovered_4 {f : E → EReal} {σ : ℝ}
    (h : subdifferential_strong_monotonicity f σ) (x y : E)
    {gₓ gᵧ : Module.Dual ℝ E} (hgₓ : gₓ ∈ ∂f(x)) (hgᵧ : gᵧ ∈ ∂f(y)) :
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ (gₓ - gᵧ) (x - y) := by
  first
  | exact _root_.subdifferential_strong_monotonicity.apply
  | exact _root_.subdifferential_strong_monotonicity.apply (f := f) (σ := σ) (h := h) (x := x) (y := y) (gₓ := gₓ) (gᵧ := gᵧ) (hgₓ := hgₓ) (hgᵧ := hgᵧ)
  | solve | apply _root_.subdifferential_strong_monotonicity.apply <;> assumption
  | solve | symm; apply _root_.subdifferential_strong_monotonicity.apply <;> assumption

#print axioms subdifferential_strong_monotonicity.recovered_4
alias «subdifferential_strong_monotonicity».«apply» := subdifferential_strong_monotonicity.recovered_4

@[simp] theorem recovered_5
    {f : E → EReal} {σ : ℝ} :
    subdifferential_strong_monotonicity f σ ↔
      ∀ x y : E, ∀ gₓ ∈ ∂ f(x), ∀ gᵧ ∈ ∂ f(y),
        σ * ‖x - y‖ ^ (2 : ℕ) ≤ (gₓ - gᵧ) (x - y) := by
  first
  | exact _root_.subdifferential_strong_monotonicity_iff
  | exact _root_.subdifferential_strong_monotonicity_iff (f := f) (σ := σ)
  | solve | apply _root_.subdifferential_strong_monotonicity_iff <;> assumption
  | solve | symm; apply _root_.subdifferential_strong_monotonicity_iff <;> assumption

#print axioms recovered_5
alias «subdifferential_strong_monotonicity_iff» := recovered_5

lemma recovered_6
    {f : E → EReal} {σ : ℝ} (hσ : 0 < σ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal)) :
    subgradient_quadratic_lower_bound f σ := by
  first
  | exact _root_.subgradientQuadraticLowerBound_of_strongConvexOn
  | exact _root_.subgradientQuadraticLowerBound_of_strongConvexOn (f := f) (σ := σ) (hσ := hσ) (h_ne_bot := h_ne_bot) (hstrong := hstrong)
  | solve | apply _root_.subgradientQuadraticLowerBound_of_strongConvexOn <;> assumption
  | solve | symm; apply _root_.subgradientQuadraticLowerBound_of_strongConvexOn <;> assumption

#print axioms recovered_6
alias «subgradientQuadraticLowerBound_of_strongConvexOn» := recovered_6

lemma recovered_7
    {f : E → EReal} {σ : ℝ} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hquad : subgradient_quadratic_lower_bound f σ) :
    subdifferential_strong_monotonicity f σ := by
  first
  | exact _root_.subdifferentialStrongMonotonicity_of_subgradientQuadraticLowerBound
  | exact _root_.subdifferentialStrongMonotonicity_of_subgradientQuadraticLowerBound (f := f) (σ := σ) (h_ne_bot := h_ne_bot) (hquad := hquad)
  | solve | apply _root_.subdifferentialStrongMonotonicity_of_subgradientQuadraticLowerBound <;> assumption
  | solve | symm; apply _root_.subdifferentialStrongMonotonicity_of_subgradientQuadraticLowerBound <;> assumption

#print axioms recovered_7
alias «subdifferentialStrongMonotonicity_of_subgradientQuadraticLowerBound» := recovered_7

lemma recovered_8
    {f : E → EReal} (hf_convex : is_convex_function f) {x y : E}
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f) :
    Set.Icc (0 : ℝ) 1 ⊆ effective_domain (fun t : ℝ ↦ f (AffineMap.lineMap x y t)) := by
  first
  | exact _root_.lineMap_mem_effectiveDomain
  | exact _root_.lineMap_mem_effectiveDomain (f := f) (hf_convex := hf_convex) (x := x) (y := y) (hx := hx) (hy := hy)
  | solve | apply _root_.lineMap_mem_effectiveDomain <;> assumption
  | solve | symm; apply _root_.lineMap_mem_effectiveDomain <;> assumption

#print axioms recovered_8
alias «lineMap_mem_effectiveDomain» := recovered_8

lemma recovered_9
    {f : E → EReal} {x y : E} {t : ℝ} {g : Module.Dual ℝ E}
    (hg : g ∈ ∂f(AffineMap.lineMap x y t)) :
    g (y - x) ∈ euclideanSubdifferential (fun τ : ℝ ↦ f (AffineMap.lineMap x y τ)) t := by
  first
  | exact _root_.lineSlope_mem_euclideanSubdifferential_of_mem_subdifferential
  | exact _root_.lineSlope_mem_euclideanSubdifferential_of_mem_subdifferential (f := f) (x := x) (y := y) (t := t) (g := g) (hg := hg)
  | solve | apply _root_.lineSlope_mem_euclideanSubdifferential_of_mem_subdifferential <;> assumption
  | solve | symm; apply _root_.lineSlope_mem_euclideanSubdifferential_of_mem_subdifferential <;> assumption

#print axioms recovered_9
alias «lineSlope_mem_euclideanSubdifferential_of_mem_subdifferential» := recovered_9

lemma recovered_10
    {f : E → EReal} {σ : ℝ} (hmono : subdifferential_strong_monotonicity f σ)
    {x y : E} {t : ℝ} (ht : 0 < t) {g₀ gₜ : Module.Dual ℝ E}
    (hg₀ : g₀ ∈ ∂f(x)) (hgₜ : gₜ ∈ ∂f(AffineMap.lineMap x y t)) :
    σ * t * ‖y - x‖ ^ (2 : ℕ) ≤ gₜ (y - x) - g₀ (y - x) := by
  first
  | exact _root_.lineSlopeGap_of_subdifferentialStrongMonotonicity
  | exact _root_.lineSlopeGap_of_subdifferentialStrongMonotonicity (f := f) (σ := σ) (hmono := hmono) (x := x) (y := y) (t := t) (ht := ht) (g₀ := g₀) (gₜ := gₜ) (hg₀ := hg₀) (hgₜ := hgₜ)
  | solve | apply _root_.lineSlopeGap_of_subdifferentialStrongMonotonicity <;> assumption
  | solve | symm; apply _root_.lineSlopeGap_of_subdifferentialStrongMonotonicity <;> assumption

#print axioms recovered_10
alias «lineSlopeGap_of_subdifferentialStrongMonotonicity» := recovered_10

lemma recovered_11
    {φ : ℝ → EReal} {A B : ℝ}
    (h_ne_bot : ∀ z, φ z ≠ ⊥) (h_closed : LowerSemicontinuous φ)
    (h_convex : is_convex_function φ)
    (hdom : Set.Icc (0 : ℝ) 1 ⊆ effective_domain φ)
    (hderiv_lower :
      ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        A + B * t ≤ derivWithin (fun s ↦ (φ s).toReal) (Set.Ioi t) t) :
    A + B / 2 ≤ (φ 1).toReal - (φ 0).toReal := by
  first
  | exact _root_.lineRestriction_endpointLowerBound_of_rightDerivLowerBound
  | exact _root_.lineRestriction_endpointLowerBound_of_rightDerivLowerBound (φ := φ) (A := A) (B := B) (h_ne_bot := h_ne_bot) (h_closed := h_closed) (h_convex := h_convex) (hdom := hdom) (hderiv_lower := hderiv_lower)
  | solve | apply _root_.lineRestriction_endpointLowerBound_of_rightDerivLowerBound <;> assumption
  | solve | symm; apply _root_.lineRestriction_endpointLowerBound_of_rightDerivLowerBound <;> assumption

#print axioms recovered_11
alias «lineRestriction_endpointLowerBound_of_rightDerivLowerBound» := recovered_11

lemma recovered_12
    [FiniteDimensional ℝ E] {f : E → EReal} (hf_proper : IsProperExtendedRealFunction f)
    (hf_convex : is_convex_function f) :
    (intrinsicInterior ℝ (effective_domain f)).Nonempty := by
  first
  | exact _root_.intrinsicInterior_effectiveDomain_nonempty_of_proper_convex
  | exact _root_.intrinsicInterior_effectiveDomain_nonempty_of_proper_convex (f := f) (hf_proper := hf_proper) (hf_convex := hf_convex)
  | solve | apply _root_.intrinsicInterior_effectiveDomain_nonempty_of_proper_convex <;> assumption
  | solve | symm; apply _root_.intrinsicInterior_effectiveDomain_nonempty_of_proper_convex <;> assumption

#print axioms recovered_12
alias «intrinsicInterior_effectiveDomain_nonempty_of_proper_convex» := recovered_12

lemma recovered_13
    [FiniteDimensional ℝ E] {f : E → EReal} (hf_convex : is_convex_function f)
    {x z : E} (hx : x ∈ effective_domain f)
    (hz : z ∈ intrinsicInterior ℝ (effective_domain f)) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    (1 - α) • x + α • z ∈ intrinsicInterior ℝ (effective_domain f) := by
  first
  | exact _root_.convexCombo_mem_intrinsicInterior_effectiveDomain
  | exact _root_.convexCombo_mem_intrinsicInterior_effectiveDomain (f := f) (hf_convex := hf_convex) (x := x) (z := z) (hx := hx) (hz := hz) (α := α) (hα := hα)
  | solve | apply _root_.convexCombo_mem_intrinsicInterior_effectiveDomain <;> assumption
  | solve | symm; apply _root_.convexCombo_mem_intrinsicInterior_effectiveDomain <;> assumption

#print axioms recovered_13
alias «convexCombo_mem_intrinsicInterior_effectiveDomain» := recovered_13
end

section Euclidean

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

                                                                      
                                                                                      
                                                                                               

                                                                                            

def recovered_14 (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x : E, ∀ g ∈ euclideanSubdifferential f x, ∀ y ∈ effective_domain f,
    f y ≥ f x + ((inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal)

                                                                                       
                                                  

example : @recovered_14 = (by first | exact @_root_.euclidean_subgradient_quadratic_lower_bound | (apply _root_.euclidean_subgradient_quadratic_lower_bound <;> assumption) | (intros; apply _root_.euclidean_subgradient_quadratic_lower_bound <;> assumption)) := rfl
#print axioms recovered_14
abbrev euclidean_subgradient_quadratic_lower_bound (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x : E, ∀ g ∈ euclideanSubdifferential f x, ∀ y ∈ effective_domain f,
    f y ≥ f x + ((inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal)

                                                                                       
                                                  

theorem recovered_15
    {f : E → EReal} {σ : ℝ} :
    euclidean_subgradient_quadratic_lower_bound f σ ↔
      ∀ x : E, ∀ g ∈ euclideanSubdifferential f x, ∀ y ∈ effective_domain f,
        f y ≥ f x + ((inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.euclidean_subgradient_quadratic_lower_bound_iff
  | exact _root_.euclidean_subgradient_quadratic_lower_bound_iff (f := f) (σ := σ)
  | solve | apply _root_.euclidean_subgradient_quadratic_lower_bound_iff <;> assumption
  | solve | symm; apply _root_.euclidean_subgradient_quadratic_lower_bound_iff <;> assumption

#print axioms recovered_15
alias «euclidean_subgradient_quadratic_lower_bound_iff» := recovered_15

def recovered_16 (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x y : E, ∀ gₓ ∈ euclideanSubdifferential f x, ∀ gᵧ ∈ euclideanSubdifferential f y,
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gₓ - gᵧ) (x - y)

                                                                                         
                                                             

example : @recovered_16 = (by first | exact @_root_.euclidean_subdifferential_strong_monotonicity | (apply _root_.euclidean_subdifferential_strong_monotonicity <;> assumption) | (intros; apply _root_.euclidean_subdifferential_strong_monotonicity <;> assumption)) := rfl
#print axioms recovered_16
abbrev euclidean_subdifferential_strong_monotonicity (f : E → EReal) (σ : ℝ) : Prop :=
  ∀ x y : E, ∀ gₓ ∈ euclideanSubdifferential f x, ∀ gᵧ ∈ euclideanSubdifferential f y,
    σ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gₓ - gᵧ) (x - y)

                                                                                         
                                                             

theorem recovered_17
    {f : E → EReal} {σ : ℝ} :
    euclidean_subdifferential_strong_monotonicity f σ ↔
      ∀ x y : E, ∀ gₓ ∈ euclideanSubdifferential f x, ∀ gᵧ ∈ euclideanSubdifferential f y,
        σ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gₓ - gᵧ) (x - y) := by
  first
  | exact _root_.euclidean_subdifferential_strong_monotonicity_iff
  | exact _root_.euclidean_subdifferential_strong_monotonicity_iff (f := f) (σ := σ)
  | solve | apply _root_.euclidean_subdifferential_strong_monotonicity_iff <;> assumption
  | solve | symm; apply _root_.euclidean_subdifferential_strong_monotonicity_iff <;> assumption

#print axioms recovered_17
alias «euclidean_subdifferential_strong_monotonicity_iff» := recovered_17

lemma recovered_18
    [FiniteDimensional ℝ E] {f : E → EReal} {x : E} {g : Module.Dual ℝ E}
    (hg : g ∈ ∂f(x)) :
    ∃ w ∈ euclideanSubdifferential f x, ∀ u : E, g u = inner ℝ w u := by
  first
  | exact _root_.existsEuclideanSubgradient_of_memSubdifferential
  | exact _root_.existsEuclideanSubgradient_of_memSubdifferential (f := f) (x := x) (g := g) (hg := hg)
  | solve | apply _root_.existsEuclideanSubgradient_of_memSubdifferential <;> assumption
  | solve | symm; apply _root_.existsEuclideanSubgradient_of_memSubdifferential <;> assumption

#print axioms recovered_18
alias «existsEuclideanSubgradient_of_memSubdifferential» := recovered_18

lemma recovered_19
    {φ : ℝ → EReal} {a b t s : ℝ} (h_convex : is_convex_function φ)
    (h_ne_bot : ∀ z, φ z ≠ ⊥) (hdom : Set.Icc a b ⊆ effective_domain φ)
    (ht : t ∈ Set.Ioo a b) (hs : s ∈ euclideanSubdifferential φ t) :
    s ≤ derivWithin (fun x ↦ (φ x).toReal) (Set.Ioi t) t := by
  first
  | exact _root_.leRightDeriv_of_memEuclideanSubdifferentialOnIoo
  | exact _root_.leRightDeriv_of_memEuclideanSubdifferentialOnIoo (φ := φ) (a := a) (b := b) (t := t) (s := s) (h_convex := h_convex) (h_ne_bot := h_ne_bot) (hdom := hdom) (ht := ht) (hs := hs)
  | solve | apply _root_.leRightDeriv_of_memEuclideanSubdifferentialOnIoo <;> assumption
  | solve | symm; apply _root_.leRightDeriv_of_memEuclideanSubdifferentialOnIoo <;> assumption

#print axioms recovered_19
alias «leRightDeriv_of_memEuclideanSubdifferentialOnIoo» := recovered_19

lemma recovered_20
    {f : E → EReal} {σ : ℝ} (hσ : 0 < σ) (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hstrong : StrongConvexOn (effective_domain f) σ (fun z ↦ (f z).toReal)) :
    euclidean_subgradient_quadratic_lower_bound f σ := by
  first
  | exact _root_.euclideanSubgradientQuadraticLowerBound_of_strongConvexOn
  | exact _root_.euclideanSubgradientQuadraticLowerBound_of_strongConvexOn (f := f) (σ := σ) (hσ := hσ) (h_ne_bot := h_ne_bot) (hstrong := hstrong)
  | solve | apply _root_.euclideanSubgradientQuadraticLowerBound_of_strongConvexOn <;> assumption
  | solve | symm; apply _root_.euclideanSubgradientQuadraticLowerBound_of_strongConvexOn <;> assumption

#print axioms recovered_20
alias «euclideanSubgradientQuadraticLowerBound_of_strongConvexOn» := recovered_20

lemma recovered_21
    {f : E → EReal} {σ : ℝ} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hquad : euclidean_subgradient_quadratic_lower_bound f σ) :
    euclidean_subdifferential_strong_monotonicity f σ := by
  first
  | exact _root_.euclidean_subdifferential_strong_monotonicity_of_quadratic_lower_bound
  | exact _root_.euclidean_subdifferential_strong_monotonicity_of_quadratic_lower_bound (f := f) (σ := σ) (h_ne_bot := h_ne_bot) (hquad := hquad)
  | solve | apply _root_.euclidean_subdifferential_strong_monotonicity_of_quadratic_lower_bound <;> assumption
  | solve | symm; apply _root_.euclidean_subdifferential_strong_monotonicity_of_quadratic_lower_bound <;> assumption

#print axioms recovered_21
alias «euclideanSubdifferentialStrongMonotonicity_of_euclideanSubgradientQuadraticLowerBound» := recovered_21

lemma recovered_22
    {x y : E} {σ : ℝ} :
    inner ℝ (σ • x) (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) =
      (σ / 2) * ‖y‖ ^ (2 : ℕ) - (σ / 2) * ‖x‖ ^ (2 : ℕ) := by
  first
  | exact _root_.quadraticShiftCorrection_eq
  | exact _root_.quadraticShiftCorrection_eq (x := x) (y := y) (σ := σ)
  | solve | apply _root_.quadraticShiftCorrection_eq <;> assumption
  | solve | symm; apply _root_.quadraticShiftCorrection_eq <;> assumption

#print axioms recovered_22
alias «quadraticShiftCorrection_eq» := recovered_22

lemma recovered_23
    {f : E → EReal} {σ : ℝ} (h_ne_bot : ∀ z, f z ≠ ⊥)
    (hquad : euclidean_subgradient_quadratic_lower_bound f σ)
    {x y u : E} (hu : u ∈ euclideanSubdifferential f x) (hy : y ∈ effective_domain f) :
    f y - ((((σ / 2) * ‖y‖ ^ (2 : ℕ) : ℝ) : EReal)) ≥
      f x - ((((σ / 2) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal)) +
        ((inner ℝ (u - σ • x) (y - x) : ℝ) : EReal) := by
  first
  | exact _root_.quadraticShiftSupport_of_euclideanSubgradientQuadraticLowerBound
  | exact _root_.quadraticShiftSupport_of_euclideanSubgradientQuadraticLowerBound (f := f) (σ := σ) (h_ne_bot := h_ne_bot) (hquad := hquad) (x := x) (y := y) (u := u) (hu := hu) (hy := hy)
  | solve | apply _root_.quadraticShiftSupport_of_euclideanSubgradientQuadraticLowerBound <;> assumption
  | solve | symm; apply _root_.quadraticShiftSupport_of_euclideanSubgradientQuadraticLowerBound <;> assumption

#print axioms recovered_23
alias «quadraticShiftSupport_of_euclideanSubgradientQuadraticLowerBound» := recovered_23

lemma recovered_24
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hmono : euclidean_subdifferential_strong_monotonicity f σ)
    {x y : E} {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {g : E} (hg : g ∈ euclideanSubdifferential f x)
    {ξ : Module.Dual ℝ E} (hξ : ξ ∈ ∂f(AffineMap.lineMap x y t)) :
    inner ℝ g (y - x) + σ * t * ‖y - x‖ ^ (2 : ℕ) ≤ ξ (y - x) := by
  first
  | exact _root_.ambientSlopeLowerBound_of_euclideanStrongMonotonicity
  | exact _root_.ambientSlopeLowerBound_of_euclideanStrongMonotonicity (f := f) (σ := σ) (hmono := hmono) (x := x) (y := y) (t := t) (ht := ht) (g := g) (hg := hg) (ξ := ξ) (hξ := hξ)
  | solve | apply _root_.ambientSlopeLowerBound_of_euclideanStrongMonotonicity <;> assumption
  | solve | symm; apply _root_.ambientSlopeLowerBound_of_euclideanStrongMonotonicity <;> assumption

#print axioms recovered_24
alias «ambientSlopeLowerBound_of_euclideanStrongMonotonicity» := recovered_24

lemma recovered_25
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (hmono : euclidean_subdifferential_strong_monotonicity f σ)
    {x y : E} {g : E} (hg : g ∈ euclideanSubdifferential f x)
    (hy : y ∈ intrinsicInterior ℝ (effective_domain f)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      inner ℝ g (y - x) + σ * t * ‖y - x‖ ^ (2 : ℕ) ≤
        derivWithin (fun s ↦ (f (AffineMap.lineMap x y s)).toReal) (Set.Ioi t) t := by
  first
  | exact _root_.lineRestriction_rightDerivLowerBound_of_euclideanStrongMonotonicity
  | exact _root_.lineRestriction_rightDerivLowerBound_of_euclideanStrongMonotonicity (f := f) (σ := σ) (hf_proper := hf_proper) (hf_convex := hf_convex) (hmono := hmono) (x := x) (y := y) (g := g) (hg := hg) (hy := hy)
  | solve | apply _root_.lineRestriction_rightDerivLowerBound_of_euclideanStrongMonotonicity <;> assumption
  | solve | symm; apply _root_.lineRestriction_rightDerivLowerBound_of_euclideanStrongMonotonicity <;> assumption

#print axioms recovered_25
alias «lineRestriction_rightDerivLowerBound_of_euclideanStrongMonotonicity» := recovered_25

lemma recovered_26
    {L R : ℝ → ℝ}
    (hL : ContinuousOn L (Set.Icc (0 : ℝ) 1))
    (hR : ContinuousOn R (Set.Icc (0 : ℝ) 1))
    (hle : ∀ α ∈ Set.Ioc (0 : ℝ) 1, L α ≤ R α) :
    L 0 ≤ R 0 := by
  first
  | exact _root_.leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn
  | exact _root_.leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn (L := L) (R := R) (hL := hL) (hR := hR) (hle := hle)
  | solve | apply _root_.leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn <;> assumption
  | solve | symm; apply _root_.leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn <;> assumption

#print axioms recovered_26
alias «leftEndpoint_le_of_forall_mem_Ioc_of_continuousOn» := recovered_26

lemma recovered_27
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (hmono : euclidean_subdifferential_strong_monotonicity f σ)
    {x y g : E} (hg : g ∈ euclideanSubdifferential f x)
    (hy : y ∈ intrinsicInterior ℝ (effective_domain f)) :
    f y ≥ f x + ((inner ℝ g (y - x) + (σ / 2) * ‖y - x‖ ^ (2 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.euclideanSubgradientQuadraticLowerBound_at_intrinsicInterior
  | exact _root_.euclideanSubgradientQuadraticLowerBound_at_intrinsicInterior (f := f) (σ := σ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hmono := hmono) (x := x) (y := y) (g := g) (hg := hg) (hy := hy)
  | solve | apply _root_.euclideanSubgradientQuadraticLowerBound_at_intrinsicInterior <;> assumption
  | solve | symm; apply _root_.euclideanSubgradientQuadraticLowerBound_at_intrinsicInterior <;> assumption

#print axioms recovered_27
alias «euclideanSubgradientQuadraticLowerBound_at_intrinsicInterior» := recovered_27

lemma recovered_28
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (hmono : euclidean_subdifferential_strong_monotonicity f σ) :
    euclidean_subgradient_quadratic_lower_bound f σ := by
  first
  | exact _root_.euclidean_subgradient_quadratic_lower_bound_of_strong_monotonicity
  | exact _root_.euclidean_subgradient_quadratic_lower_bound_of_strong_monotonicity (f := f) (σ := σ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hmono := hmono)
  | solve | apply _root_.euclidean_subgradient_quadratic_lower_bound_of_strong_monotonicity <;> assumption
  | solve | symm; apply _root_.euclidean_subgradient_quadratic_lower_bound_of_strong_monotonicity <;> assumption

#print axioms recovered_28
alias «euclideanSubgradientQuadraticLowerBound_of_euclideanSubdifferentialStrongMonotonicity» := recovered_28

lemma recovered_29
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ}
    (hf_proper : IsProperExtendedRealFunction f) (hf_convex : is_convex_function f)
    (hquad : euclidean_subgradient_quadratic_lower_bound f σ)
    {x y z : E} {t α : ℝ}
    (hx : x ∈ effective_domain f) (hy : y ∈ effective_domain f)
    (hz : z ∈ intrinsicInterior ℝ (effective_domain f))
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    let ψ := fun p : E ↦ (f p).toReal - (σ / 2) * ‖p‖ ^ (2 : ℕ)
    ψ (AffineMap.lineMap ((1 - α) • x + α • z) y t) ≤
      (1 - t) * ψ ((1 - α) • x + α • z) + t * ψ y := by
  first
  | exact _root_.shiftedChordJensen_of_quadraticShiftSupport
  | exact _root_.shiftedChordJensen_of_quadraticShiftSupport (f := f) (σ := σ) (hf_proper := hf_proper) (hf_convex := hf_convex) (hquad := hquad) (x := x) (y := y) (z := z) (t := t) (α := α) (hx := hx) (hy := hy) (hz := hz) (ht := ht) (hα := hα)
  | solve | apply _root_.shiftedChordJensen_of_quadraticShiftSupport <;> assumption
  | solve | symm; apply _root_.shiftedChordJensen_of_quadraticShiftSupport <;> assumption

#print axioms recovered_29
alias «shiftedChordJensen_of_quadraticShiftSupport» := recovered_29

lemma recovered_30
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    (hquad : euclidean_subgradient_quadratic_lower_bound f σ) :
    is_strongly_convex_function f σ := by
  first
  | exact _root_.isStronglyConvexFunction_of_euclideanSubgradientQuadraticLowerBound
  | exact _root_.isStronglyConvexFunction_of_euclideanSubgradientQuadraticLowerBound (f := f) (σ := σ) (hσ := hσ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex) (hquad := hquad)
  | solve | apply _root_.isStronglyConvexFunction_of_euclideanSubgradientQuadraticLowerBound <;> assumption
  | solve | symm; apply _root_.isStronglyConvexFunction_of_euclideanSubgradientQuadraticLowerBound <;> assumption

#print axioms recovered_30
alias «isStronglyConvexFunction_of_euclideanSubgradientQuadraticLowerBound» := recovered_30

theorem recovered_31
    [FiniteDimensional ℝ E] (f : E → EReal) (σ : ℝ) (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    List.TFAE
      [is_strongly_convex_function f σ,
        euclidean_subgradient_quadratic_lower_bound f σ,
        euclidean_subdifferential_strong_monotonicity f σ] := by
  first
  | exact _root_.strong_convexity_tfae_quadratic_lower_bound_strong_monotonicity
  | exact _root_.strong_convexity_tfae_quadratic_lower_bound_strong_monotonicity (f := f) (σ := σ) (hσ := hσ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.strong_convexity_tfae_quadratic_lower_bound_strong_monotonicity <;> assumption
  | solve | symm; apply _root_.strong_convexity_tfae_quadratic_lower_bound_strong_monotonicity <;> assumption

#print axioms recovered_31
alias «strongConvexOn_tfae_subgradient_quadratic_lower_bound_strong_monotonicity» := recovered_31

theorem recovered_32
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    is_strongly_convex_function f σ ↔ euclidean_subgradient_quadratic_lower_bound f σ := by
  first
  | exact _root_.is_strongly_convex_function_iff_euclidean_quadratic_lower_bound
  | exact _root_.is_strongly_convex_function_iff_euclidean_quadratic_lower_bound (f := f) (σ := σ) (hσ := hσ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.is_strongly_convex_function_iff_euclidean_quadratic_lower_bound <;> assumption
  | solve | symm; apply _root_.is_strongly_convex_function_iff_euclidean_quadratic_lower_bound <;> assumption

#print axioms recovered_32
alias «is_strongly_convex_function_iff_euclidean_subgradient_quadratic_lower_bound» := recovered_32

theorem recovered_33
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    is_strongly_convex_function f σ ↔ euclidean_subdifferential_strong_monotonicity f σ := by
  first
  | exact _root_.is_strongly_convex_function_iff_euclidean_strong_monotonicity
  | exact _root_.is_strongly_convex_function_iff_euclidean_strong_monotonicity (f := f) (σ := σ) (hσ := hσ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.is_strongly_convex_function_iff_euclidean_strong_monotonicity <;> assumption
  | solve | symm; apply _root_.is_strongly_convex_function_iff_euclidean_strong_monotonicity <;> assumption

#print axioms recovered_33
alias «is_strongly_convex_function_iff_euclidean_subdifferential_strong_monotonicity» := recovered_33

theorem
    recovered_34
    [FiniteDimensional ℝ E] {f : E → EReal} {σ : ℝ} (hσ : 0 < σ)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    euclidean_subgradient_quadratic_lower_bound f σ ↔
      euclidean_subdifferential_strong_monotonicity f σ := by
  first
  | exact _root_.euclidean_subgradient_quadratic_lower_bound_iff_euclidean_subdifferential_strong_monotonicity
  | exact _root_.euclidean_subgradient_quadratic_lower_bound_iff_euclidean_subdifferential_strong_monotonicity (f := f) (σ := σ) (hσ := hσ) (hf_proper := hf_proper) (hf_closed := hf_closed) (hf_convex := hf_convex)
  | solve | apply _root_.euclidean_subgradient_quadratic_lower_bound_iff_euclidean_subdifferential_strong_monotonicity <;> assumption
  | solve | symm; apply _root_.euclidean_subgradient_quadratic_lower_bound_iff_euclidean_subdifferential_strong_monotonicity <;> assumption

#print axioms recovered_34
alias «euclidean_subgradient_quadratic_lower_bound_iff_euclidean_subdifferential_strong_monotonicity» := recovered_34
end Euclidean



end Recovery_F_73f98179c73dfe644f2ebffd
