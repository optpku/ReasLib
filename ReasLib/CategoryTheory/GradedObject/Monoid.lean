/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoid objects from homogeneous multiplication maps

For a naturally graded object, a degree-zero unit and multiplication maps between every pair of
homogeneous components assemble canonically into morphisms from Mathlib's graded tensor product.
This leaf owns that coproduct assembly independently of any particular algebra construction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonObj

noncomputable section

universe u v w

namespace CategoryTheory.GradedObject.Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Unit

variable {I : Type w} [AddMonoid I] [DecidableEq I] [HasInitial C]

/-- Assemble a degree-zero unit into a morphism from the tensor unit of naturally graded
objects. -/
@[stacks 0FQW "degree-zero unit of a graded monoid object"]
noncomputable def oneHom (A : GradedObject I C) (one : 𝟙_ C ⟶ A 0) :
    (tensorUnit : GradedObject I C) ⟶ A :=
  fun n ↦ if h : n = 0 then
    (singleObjApplyIsoOfEq 0 (𝟙_ C) n h).hom ≫
      one ≫ eqToHom (congrArg A h).symm
  else
    (isInitialTensorUnitApply n h).to (A n)

end Unit

section Multiplication

variable {I : Type w} [AddMonoid I]

/-- Assemble homogeneous multiplication maps into a morphism from the graded tensor square. -/
@[stacks 0FQW "multiplication of a graded monoid object"]
noncomputable def mulHom (A : GradedObject I C) [HasTensor A A]
    (mul : ∀ i j : I, A i ⊗ A j ⟶ A (i + j)) : tensorObj A A ⟶ A :=
  fun _ ↦ tensorObjDesc (X₁ := A) (X₂ := A) fun i j h ↦
    mul i j ≫ eqToHom (congrArg A h)

end Multiplication

section Action

variable {I : Type w} [AddMonoid I]

/-- Assemble homogeneous right-action maps into a morphism from the graded tensor product. -/
noncomputable def actionHom (M A : GradedObject I C) [HasTensor M A]
    (act : ∀ i j : I, M i ⊗ A j ⟶ M (i + j)) : tensorObj M A ⟶ M :=
  fun _ ↦ tensorObjDesc (X₁ := M) (X₂ := A) fun i j h ↦
    act i j ≫ eqToHom (congrArg M h)

end Action

section NatMonoid

variable [HasFiniteCoproducts C]
variable [∀ X : C, PreservesFiniteCoproducts ((curriedTensor C).obj X)]
variable [∀ X : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj X)]

/-- Assemble homogeneous unit and multiplication maps, together with their categorical laws,
into Mathlib's monoid-object structure on a naturally graded object. -/
@[stacks 0FQW "naturally graded monoid-object constructor", implicit_reducible]
noncomputable def monObj (A : GradedObject ℕ C) (one : 𝟙_ C ⟶ A 0)
    (mul : ∀ i j : ℕ, A i ⊗ A j ⟶ A (i + j))
    (one_mul : oneHom A one ▷ A ≫ mulHom A mul = (λ_ A).hom)
    (mul_one : A ◁ oneHom A one ≫ mulHom A mul = (ρ_ A).hom)
    (mul_assoc : (mulHom A mul ▷ A) ≫ mulHom A mul =
      (α_ A A A).hom ≫ (A ◁ mulHom A mul) ≫ mulHom A mul) : MonObj A where
  one := oneHom A one
  mul := mulHom A mul
  one_mul := one_mul
  mul_one := mul_one
  mul_assoc := mul_assoc

/-- Bundle a naturally graded object with assembled homogeneous multiplication as an object of
`Mon (GradedObject ℕ C)`. -/
@[stacks 0FQW "bundled naturally graded monoid", implicit_reducible]
noncomputable def mon (A : GradedObject ℕ C) (one : 𝟙_ C ⟶ A 0)
    (mul : ∀ i j : ℕ, A i ⊗ A j ⟶ A (i + j))
    (one_mul : oneHom A one ▷ A ≫ mulHom A mul = (λ_ A).hom)
    (mul_one : A ◁ oneHom A one ≫ mulHom A mul = (ρ_ A).hom)
    (mul_assoc : (mulHom A mul ▷ A) ≫ mulHom A mul =
      (α_ A A A).hom ≫ (A ◁ mulHom A mul) ≫ mulHom A mul) :
    Mon (GradedObject ℕ C) where
  X := A
  mon := monObj A one mul one_mul mul_one mul_assoc

end NatMonoid

end CategoryTheory.GradedObject.Monoidal
