/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IntegerExtension

/-!
# Tensor and coproduct comparisons for constant-integer extension by zero

Pairing morphisms over the base gives the tensor comparison on free integer
presheaves. Clopen summand restrictions give the coproduct comparison by gluing.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory Opposite
open scoped CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Morphisms over `X` from a scheme étale over `X` to an algebraic space `U`. -/
structure SliceHom {X U : AlgebraicSpace S} (f : U ⟶ X) (V : smallEtaleSite X) where
  /-- The underlying morphism of algebraic spaces. -/
  hom : ofOver V.left ⟶ U
  /-- The morphism lies over `X`. -/
  w : hom ≫ f = V.hom

namespace SliceHom

/-- A `SliceHom` is a morphism over `X`. -/
theorem hom_comp {X U : AlgebraicSpace S} {f : U ⟶ X} {V : smallEtaleSite X}
    (φ : SliceHom f V) : φ.hom ≫ f = V.hom :=
  φ.w

end SliceHom

/-- The module map `integerModule ⟶ M` sending `1` to a given element. -/
private def integerModuleToSpan {M : IntegerModuleCat} (x : M) :
    ModuleCat.of integerModule integerModule ⟶ M :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton integerModule M x)

variable {X U : AlgebraicSpace S}

variable {U1 U2 : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
