/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Eventual

/-!
# Kernels and cokernels of morphisms of ℤ_[ℓ]-sheaves

The cokernel of a morphism of `ℤ_[ℓ]`-sheaves is the inverse system of stagewise cokernels.
The kernel is obtained by applying `ofEventuallyConstant` to the stable-image system of
naive kernels, whose stage `n` is the kernel of the map from the naive kernel into the
product of cokernels of later transitions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf CategoryTheory.SequentialInverseSystem
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The naive inverse system of stagewise kernels of a morphism of `ℤ_[ℓ]`-sheaves. -/
abbrev naiveKerSystem {F G : ZEllSheaf X ℓ} (α : Hom F G) :
    SequentialInverseSystem (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  kernel (hom α)

/-- Stage `n` of the naive kernel system is the kernel of the stage-`n` component. -/
def naiveKerSystem_objIso {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (naiveKerSystem α).family n ≅ kernel (hom_app α n) :=
  PreservesKernel.iso
    ((CategoryTheory.evaluation ℕᵒᵖ (Sheaf X.smallEtaleTopology AddCommGrpCat.{u})).obj (op n)) (hom α)

/-- The map from naive kernel stage `n` to the product of cokernels of all later
transitions. Its kernel is the stable image at stage `n`. -/
def stableImageToCokernelProduct {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    (naiveKerSystem α).family n ⟶
      ∏ᶜ fun k : ℕ ↦ cokernel ((naiveKerSystem α).transitionMap (Nat.le_add_left n k)) :=
  Pi.lift fun k ↦
    cokernel.π ((naiveKerSystem α).transitionMap (Nat.le_add_left n k))

/-- Stage `n` of the stable-image tower, i.e. the intersection of images of
transitions from later naive kernel stages. -/
def stableImageStage {F G : ZEllSheaf X ℓ} (α : Hom F G) (n : ℕ) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  kernel (stableImageToCokernelProduct α n)

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
