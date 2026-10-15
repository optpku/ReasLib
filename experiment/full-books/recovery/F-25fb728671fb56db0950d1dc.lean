import Lean
import Mathlib
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap00.section03_part3
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_25fb728671fb56db0950d1dc



open scoped BigOperators

section Chap00
section Section03

universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

/-  Definition 0.3.10: For sets `A` and `B`, the Cartesian product is the set of ordered
pairs `(x, y)` with `x ∈ A` and `y ∈ B`, written `A × B`. -/

abbrev recovered_0 (A : Set α) (B : Set β) : Set (α × β) :=
  A ×ˢ B

/-  The book's Cartesian product coincides with mathlib's set product. -/

example : @recovered_0 = @_root_.cartesianProductElementCollection := rfl
#print axioms recovered_0

theorem recovered_1 (A : Set α) (B : Set β) :
    cartesianProductElementCollection A B = A ×ˢ B := by
  first
  | exact _root_.cartesianProductElementCollection_eq
  | solve | apply _root_.cartesianProductElementCollection_eq <;> assumption

#print axioms recovered_1

theorem recovered_2 {A : Set α} {B : Set β} {x : α} {y : β} :
    (x, y) ∈ cartesianProductElementCollection (A := A) (B := B) ↔ x ∈ A ∧ y ∈ B := by
  first
  | exact _root_.mem_cartesianProductElementCollection
  | solve | apply _root_.mem_cartesianProductElementCollection <;> assumption

#print axioms recovered_2

def recovered_3 (f : Set (α × β)) (A : Set α) (B : Set β) : Prop :=
  (∀ x ∈ A, ∃! y : β, (x, y) ∈ f) ∧ f ⊆ A ×ˢ B

/-  The range of a relation `f` viewed as the graph of a function with domain `A`. -/

example : @recovered_3 = @_root_.IsFunctionGraph := rfl
#print axioms recovered_3

def recovered_4 (f : Set (α × β)) (A : Set α) : Set β :=
  { y | ∃ x, x ∈ A ∧ (x, y) ∈ f }

/-  Helper: from a functional graph, choose the output in `B` for each `x ∈ A`. -/

example : @recovered_4 = @_root_.functionGraphRange := rfl
#print axioms recovered_4

noncomputable def recovered_5 (f : Set (α × β)) (A : Set α) (B : Set β)
    (hf : IsFunctionGraph f A B) : {x // x ∈ A} → B := by
  classical
  intro x
  have h := hf.1 x.1 x.2
  refine ⟨Classical.choose h, ?_⟩
  have hmem : (x.1, Classical.choose h) ∈ f := (Classical.choose_spec h).1
  have hAB : (x.1, Classical.choose h) ∈ A ×ˢ B := hf.2 hmem
  exact hAB.2

/-  Helper: the chosen value from a functional graph lies in the graph. -/

example : @recovered_5 = @_root_.functionGraphToSubtypeFun := rfl
#print axioms recovered_5

lemma recovered_6 (f : Set (α × β)) (A : Set α) (B : Set β)
    (hf : IsFunctionGraph f A B) (x : {x // x ∈ A}) :
    (x.1, (functionGraphToSubtypeFun f A B hf x).1) ∈ f := by
  first
  | exact _root_.functionGraphToSubtypeFun_mem
  | solve | apply _root_.functionGraphToSubtypeFun_mem <;> assumption

#print axioms recovered_6

lemma recovered_7 (f : Set (α × β)) (A : Set α) (B : Set β)
    (hf : IsFunctionGraph f A B) (x : {x // x ∈ A}) {y : β}
    (hy : (x.1, y) ∈ f) :
    y = (functionGraphToSubtypeFun f A B hf x).1 := by
  first
  | exact _root_.functionGraphToSubtypeFun_eq_of_mem
  | solve | apply _root_.functionGraphToSubtypeFun_eq_of_mem <;> assumption

#print axioms recovered_7

def recovered_8 (A : Set α) (B : Set β) (g : {x // x ∈ A} → B) : Set (α × β) :=
  Set.range (fun x => (x.1, (g x).1))

/-  Helper: the graph of a subtype-valued function is functional with domain `A`. -/

example : @recovered_8 = @_root_.subtypeFunGraph := rfl
#print axioms recovered_8

lemma recovered_9 (A : Set α) (B : Set β) (g : {x // x ∈ A} → B) :
    IsFunctionGraph (subtypeFunGraph A B g) A B := by
  first
  | exact _root_.subtypeFunGraph_isFunctionGraph
  | solve | apply _root_.subtypeFunGraph_isFunctionGraph <;> assumption

#print axioms recovered_9

noncomputable def recovered_10 (A : Set α) (B : Set β) :
    {f : Set (α × β) // IsFunctionGraph f A B} ≃ ({x // x ∈ A} → B) := by
  classical
  refine
    { toFun := ?toFun
      invFun := ?invFun
      left_inv := ?left_inv
      right_inv := ?right_inv }
  · intro f
    exact functionGraphToSubtypeFun f.1 A B f.2
  · intro g
    exact ⟨subtypeFunGraph A B g, subtypeFunGraph_isFunctionGraph A B g⟩
  · intro f
    apply Subtype.ext
    apply Set.ext
    intro p
    rcases p with ⟨x, y⟩
    constructor
    · intro hp
      rcases hp with ⟨x', hx'⟩
      have hmem :
          (x'.1, (functionGraphToSubtypeFun f.1 A B f.2 x').1) ∈ f.1 :=
        functionGraphToSubtypeFun_mem (f := f.1) (A := A) (B := B) (hf := f.2) x'
      simpa [hx'] using hmem
    · intro hp
      have hx : x ∈ A := (f.2.2 hp).1
      have hy :
          y =
            (functionGraphToSubtypeFun f.1 A B f.2 ⟨x, hx⟩).1 :=
        functionGraphToSubtypeFun_eq_of_mem (f := f.1) (A := A) (B := B) (hf := f.2)
          (x := ⟨x, hx⟩) (y := y) hp
      refine ⟨⟨x, hx⟩, ?_⟩
      simp [hy]
  · intro g
    funext x
    apply Subtype.ext
    have hy : (x.1, (g x).1) ∈ subtypeFunGraph A B g := by
      exact ⟨x, rfl⟩
    have hy' :
        (g x).1 =
          (functionGraphToSubtypeFun (subtypeFunGraph A B g) A B
                (subtypeFunGraph_isFunctionGraph A B g) x).1 :=
      functionGraphToSubtypeFun_eq_of_mem (f := subtypeFunGraph A B g) (A := A) (B := B)
        (hf := subtypeFunGraph_isFunctionGraph A B g) (x := x) (y := (g x).1) hy
    exact hy'.symm

/-  Helper: pick a constant function in the derivative-function space. -/

example : @recovered_10 = @_root_.isFunctionGraph_equiv_subtype := rfl
#print axioms recovered_10

lemma recovered_11 :
    ∃ _F : {f : ℝ → ℝ // Differentiable ℝ f} → ℝ → ℝ, True := by
  first
  | exact _root_.exists_const_derivative_space
  | solve | apply _root_.exists_const_derivative_space <;> assumption

#print axioms recovered_11

lemma recovered_12 :
    ∃ _L : (ℝ → ℝ) → ℝ → ℝ, True := by
  first
  | exact _root_.exists_const_laplace_space
  | solve | apply _root_.exists_const_laplace_space <;> assumption

#print axioms recovered_12

lemma recovered_13 :
    ∃ _I : {g : ℝ → ℝ // ContinuousOn g (Set.Icc (0 : ℝ) 1)} → ℝ, True := by
  first
  | exact _root_.exists_const_integral_space
  | solve | apply _root_.exists_const_integral_space <;> assumption

#print axioms recovered_13

theorem recovered_14 :
    (∃ _F : {f : ℝ → ℝ // Differentiable ℝ f} → ℝ → ℝ, True) ∧
      (∃ _L : (ℝ → ℝ) → ℝ → ℝ, True) ∧
        (∃ _I : {g : ℝ → ℝ // ContinuousOn g (Set.Icc (0 : ℝ) 1)} → ℝ, True) := by
  first
  | exact _root_.calculus_function_space_examples
  | solve | apply _root_.calculus_function_space_examples <;> assumption

#print axioms recovered_14

abbrev recovered_15 (f : α → β) (C : Set α) : Set β :=
  Set.image f C

/-  The book's image of a subset is mathlib's `Set.image`. -/

example : @recovered_15 = @_root_.directImageElementCollection := rfl
#print axioms recovered_15

theorem recovered_16 (f : α → β) (C : Set α) :
    directImageElementCollection f C = Set.image f C := by
  first
  | exact _root_.directImageElementCollection_eq
  | solve | apply _root_.directImageElementCollection_eq <;> assumption

#print axioms recovered_16

abbrev recovered_17 (f : α → β) (D : Set β) : Set α :=
  f ⁻¹' D

/-  The book's inverse image coincides with mathlib's preimage. -/

example : @recovered_17 = @_root_.inverseImageElementCollection := rfl
#print axioms recovered_17

theorem recovered_18 (f : α → β) (D : Set β) :
    inverseImageElementCollection f D = (f ⁻¹' D) := by
  first
  | exact _root_.inverseImageElementCollection_eq
  | solve | apply _root_.inverseImageElementCollection_eq <;> assumption

#print axioms recovered_18

noncomputable def recovered_19 : ℝ → ℝ := fun x => Real.sin (Real.pi * x)

/-  Helper: values of `sin (π x)` on `[0, 1/2]` lie in `[0, 1]`. -/

example : @recovered_19 = @_root_.sinPiFunction := rfl
#print axioms recovered_19

lemma recovered_20 :
    Set.image sinPiFunction (Set.Icc (0 : ℝ) (1 / 2)) ⊆ Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.sinPiFunction_image_subset_Icc
  | solve | apply _root_.sinPiFunction_image_subset_Icc <;> assumption

#print axioms recovered_20

lemma recovered_21 :
    Set.Icc (0 : ℝ) 1 ⊆ Set.image sinPiFunction (Set.Icc (0 : ℝ) (1 / 2)) := by
  first
  | exact _root_.sinPiFunction_surj_Icc
  | solve | apply _root_.sinPiFunction_surj_Icc <;> assumption

#print axioms recovered_21

theorem recovered_22 :
    Set.image sinPiFunction (Set.Icc (0 : ℝ) (1 / 2)) = Set.Icc (0 : ℝ) 1 := by
  first
  | exact _root_.sinPiFunction_image_half_interval
  | solve | apply _root_.sinPiFunction_image_half_interval <;> assumption

#print axioms recovered_22

lemma recovered_23 (x : ℝ) :
    sinPiFunction x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  first
  | exact _root_.sinPiFunction_preimage_zero_iff
  | solve | apply _root_.sinPiFunction_preimage_zero_iff <;> assumption

#print axioms recovered_23

theorem recovered_24 :
    sinPiFunction ⁻¹' ({0} : Set ℝ) = Set.range fun n : ℤ => (n : ℝ) := by
  first
  | exact _root_.sinPiFunction_preimage_zero
  | solve | apply _root_.sinPiFunction_preimage_zero <;> assumption

#print axioms recovered_24

theorem recovered_25 {f : α → β} {C D : Set β} :
    f ⁻¹' (C ∪ D) = f ⁻¹' C ∪ f ⁻¹' D ∧
      f ⁻¹' (C ∩ D) = f ⁻¹' C ∩ f ⁻¹' D ∧
        f ⁻¹' (Cᶜ) = (f ⁻¹' C)ᶜ := by
  first
  | exact _root_.preimage_union_inter_compl
  | solve | apply _root_.preimage_union_inter_compl <;> assumption

#print axioms recovered_25

theorem recovered_26 {f : α → β} {C D : Set α} :
    f '' (C ∪ D) = f '' C ∪ f '' D ∧
      f '' (C ∩ D) ⊆ f '' C ∩ f '' D := by
  first
  | exact _root_.image_union_inter_subset
  | solve | apply _root_.image_union_inter_subset <;> assumption

#print axioms recovered_26

abbrev recovered_27 (f : α → β) : Prop :=
  Function.Injective f

/-  The book's injectivity is mathlib's `Function.Injective`. -/

example : @recovered_27 = @_root_.injectiveFunction := rfl
#print axioms recovered_27

theorem recovered_28 {f : α → β} :
    injectiveFunction f ↔ Function.Injective f := by
  first
  | exact _root_.injectiveFunction_iff
  | solve | apply _root_.injectiveFunction_iff <;> assumption

#print axioms recovered_28

abbrev recovered_29 (f : α → β) : Prop :=
  Function.Surjective f

/-  The book's surjectivity coincides with mathlib's `Function.Surjective`. -/

example : @recovered_29 = @_root_.surjectiveFunction := rfl
#print axioms recovered_29

theorem recovered_30 {f : α → β} :
    surjectiveFunction f ↔ Function.Surjective f := by
  first
  | exact _root_.surjectiveFunction_iff
  | solve | apply _root_.surjectiveFunction_iff <;> assumption

#print axioms recovered_30

abbrev recovered_31 (f : α → β) : Prop :=
  Function.Bijective f

/-  The book's bijectivity is mathlib's `Function.Bijective`. -/

example : @recovered_31 = @_root_.bijectiveFunction := rfl
#print axioms recovered_31

theorem recovered_32 {f : α → β} :
    bijectiveFunction f ↔ Function.Bijective f := by
  first
  | exact _root_.bijectiveFunction_iff
  | solve | apply _root_.bijectiveFunction_iff <;> assumption

#print axioms recovered_32

abbrev recovered_33 (g : β → γ) (f : α → β) : α → γ :=
  g ∘ f

/-  The book's composition of functions is mathlib's function composition. -/

example : @recovered_33 = @_root_.functionComposition := rfl
#print axioms recovered_33

theorem recovered_34 (g : β → γ) (f : α → β) :
    functionComposition (g := g) (f := f) = g ∘ f := by
  first
  | exact _root_.functionComposition_eq
  | solve | apply _root_.functionComposition_eq <;> assumption

#print axioms recovered_34

theorem recovered_35 (g : β → γ) (f : α → β) (x : α) :
    functionComposition (g := g) (f := f) x = g (f x) := by
  first
  | exact _root_.functionComposition_apply
  | solve | apply _root_.functionComposition_apply <;> assumption

#print axioms recovered_35
end Section03
end Chap00



end Recovery_F_25fb728671fb56db0950d1dc
