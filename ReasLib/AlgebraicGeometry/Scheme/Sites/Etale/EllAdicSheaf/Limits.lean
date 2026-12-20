/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.EqToHom
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Kernels

/-!
# Finite products, kernels and cokernels of ℤ_[ℓ]-sheaves

Finite products and zero objects of `ℤ_[ℓ]`-sheaves are computed stagewise on the
underlying inverse systems. Kernels and cokernels are the named `ker`/`coker`
constructions, with explicit universal morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf CategoryTheory.SequentialInverseSystem
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The inverse of the adic comparison of a `ℤ_[ℓ]`-sheaf at stage `n`. -/
def adicInv (K : ZEllSheaf X ℓ) (n : ℕ) :
    K.stage n ⟶ nsmulCokernel (K.stage (n + 1)) (ℓ ^ (n + 1)) :=
  @inv _ _ _ _ (K.adicCokernel n) (K.isAdic n)

/-- Factorization of a morphism killing `α` through the naive kernel system. -/
def toNaiveKerSystem {F G K : ZEllSheaf X ℓ} (α : Hom F G) (β : Hom K F)
    (h : β ≫ α = 0) :
    K.system ⟶ naiveKerSystem α :=
  kernel.lift (hom α) (hom β) (by
    exact congrArg (fun φ : Hom K G ↦ hom φ) h)

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
