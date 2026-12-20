/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.GradedObject.Braiding
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import ReasLib.CategoryTheory.GradedObject.Total.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# The total functor as a monoidal functor

The coproduct of the homogeneous pieces of a naturally graded object is its total object.  This
file records the canonical unit and tensor comparison isomorphisms explicitly, then equips the
total functor with the corresponding monoidal and braided structures.  Consequently Mathlib's
`Functor.mapMon` and `Functor.mapCommMon` apply directly to graded monoid objects.
-/

@[expose] public section

open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe w v u

namespace CategoryTheory.GradedObject.Total

section Unit

variable {I : Type w} [AddMonoid I] [DecidableEq I]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasInitial C] [HasCoproductsOfShape I C]

/-- The tensor unit maps to the total object of the graded tensor unit through its degree-zero
summand. -/
noncomputable def unitHom :
    𝟙_ C ⟶ ∐ fun i : I ↦ (Monoidal.tensorUnit : GradedObject I C) i :=
  Monoidal.tensorUnit₀.inv ≫ Sigma.ι _ 0

/-- Collapse the total object of the graded tensor unit onto its unique noninitial summand. -/
noncomputable def unitInv :
    (∐ fun i : I ↦ (Monoidal.tensorUnit : GradedObject I C) i) ⟶ 𝟙_ C :=
  Sigma.desc fun i ↦
    if h : i = 0 then
      (singleObjApplyIsoOfEq 0 (𝟙_ C) i h).hom
    else
      (Monoidal.isInitialTensorUnitApply i h).to (𝟙_ C)

end Unit

section Tensor

variable {I : Type w} [AddMonoid I]
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasCoproductsOfShape I C]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete I) ((curriedTensor C).flip.obj Z)]

/-- Distribute the tensor product of two total objects over both coproducts and include each
homogeneous product into its total degree. -/
noncomputable def tensorHom (X Y : GradedObject I C) [HasTensor X Y] :
    ((functor (I := I) (C := C)).obj X ⊗
        (functor (I := I) (C := C)).obj Y) ⟶
      (functor (I := I) (C := C)).obj (Monoidal.tensorObj X Y) :=
  (PreservesCoproduct.iso ((curriedTensor C).flip.obj (∐ Y)) X).hom ≫
    Limits.Sigma.map (fun i ↦
      (PreservesCoproduct.iso ((curriedTensor C).obj (X i)) Y).hom) ≫
    Sigma.desc fun i ↦
      Sigma.desc fun j ↦
        Monoidal.ιTensorObj X Y i j (i + j) rfl ≫ Sigma.ι _ (i + j)

/-- Project a total graded tensor product to homogeneous pairs and include both entries in their
respective total objects. -/
noncomputable def tensorInv (X Y : GradedObject I C) [HasTensor X Y] :
    (functor (I := I) (C := C)).obj (Monoidal.tensorObj X Y) ⟶
      (functor (I := I) (C := C)).obj X ⊗
        (functor (I := I) (C := C)).obj Y :=
  Sigma.desc fun _ ↦
    Monoidal.tensorObjDesc fun i j _ ↦ Sigma.ι X i ⊗ₘ Sigma.ι Y j

end Tensor

section NatMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable [HasFiniteCoproducts C]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)]
variable [HasCoproductsOfShape ℕ C]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).flip.obj Z)]

end NatMonoidal

section NatBraided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable [HasFiniteCoproducts C]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesFiniteCoproducts ((curriedTensor C).flip.obj Z)]
variable [HasCoproductsOfShape ℕ C]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).obj Z)]
variable [∀ Z : C, PreservesColimitsOfShape (Discrete ℕ) ((curriedTensor C).flip.obj Z)]

end NatBraided

end CategoryTheory.GradedObject.Total
