/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed structure on graded objects

For a group-graded convolution category, the degree-`n` component of the internal Hom from `X`
to `Y` is the product `∏ i, (X i ⟶[C] Y (i + n))`.  This file constructs that object and the
tensor/internal-Hom adjunction explicitly.  It is independent of rings, sheaves, and complexes.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe w u v

namespace CategoryTheory.GradedObject.InternalHom

variable {I : Type w} [AddCommGroup I]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C]
variable [HasProductsOfShape I C]
variable [∀ X Y : GradedObject I C, GradedObject.HasTensor X Y]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
variable [∀ X Y Z : GradedObject I C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
variable [DecidableEq I] [HasInitial C]
variable [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
variable [∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
variable [∀ X Y Z W : GradedObject I C, GradedObject.HasTensor₄ObjExt X Y Z W]

/-- The family whose product is the degree-`n` component of graded internal Hom. -/
noncomputable abbrev family (X Y : GradedObject I C) (n : I) : I → C :=
  fun i ↦ (ihom (X i)).obj (Y (i + n))

/-- The graded internal-Hom object, with all homogeneous source degrees retained by a product. -/
@[stacks 0FR6 "graded internal Hom object"]
noncomputable abbrev obj (X Y : GradedObject I C) : GradedObject I C :=
  fun n ↦ ∏ᶜ family X Y n

/-- Postcomposition on graded internal Hom. -/
noncomputable def map (X : GradedObject I C) {Y Y' : GradedObject I C} (f : Y ⟶ Y') :
    obj X Y ⟶ obj X Y' :=
  fun n ↦ Pi.lift fun i ↦
    Pi.π (family X Y n) i ≫ (ihom (X i)).map (f (i + n))

/-- Uncurrying a graded internal-Hom map on every homogeneous tensor summand. -/
noncomputable def uncurry {X Y Z : GradedObject I C} (f : Z ⟶ obj X Y) :
    X ⊗ Z ⟶ Y :=
  fun _ ↦ GradedObject.Monoidal.tensorObjDesc fun i j h ↦
    (X i ◁ f j) ≫
      (X i ◁ Pi.π (family X Y j) i) ≫
        (ihom.ev (X i)).app (Y (i + j)) ≫ eqToHom (congrArg Y h)

end CategoryTheory.GradedObject.InternalHom

end
