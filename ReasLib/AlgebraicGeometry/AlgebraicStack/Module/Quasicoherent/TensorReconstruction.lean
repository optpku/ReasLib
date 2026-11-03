/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.TensorUnit
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.AffineTensorPullback
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.TensorFullyFaithful
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Morphism.Affine

/-! # Reconstruction of absolute morphisms from tensor functors

Symmetric tensor functors on quasi-coherent modules of Noetherian algebraic stacks
with affine diagonal are realized by affine pullback. Compatibility and uniqueness
of already given realizations are available over arbitrary base schemes.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits
open FiberedCategoryOver.Groupoids
open scoped Bicategory TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

end AlgebraicGeometry.GroupoidsOver.QCoh
