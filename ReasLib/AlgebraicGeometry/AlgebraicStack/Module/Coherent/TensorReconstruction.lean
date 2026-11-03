/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Monoidal
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Coherent.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.TensorReconstruction
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-! # Reconstruction of absolute morphisms from coherent tensor functors

Tensor-compatible realizations are compared over arbitrary bases. Existence
for right exact symmetric tensor functors is stated over the absolute integer base.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Functor CategoryTheory.Limits CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids GroupoidsOver
open scoped Bicategory TensorProduct MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Coh

end AlgebraicGeometry.AlgebraicStack.Coh
