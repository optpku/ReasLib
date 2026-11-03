/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Stack
public import ReasLib.AlgebraicGeometry.FiniteHilbertStack.Map

/-!
# Slice 2-fibre product of a finite Hilbert stack along a Yoneda representative

The object `(Sch/U)_fppf ×_{ξ, H_d(X/Y)} H_d(X'/Y)` is the canonical
2-fibre product of the Yoneda 1-morphism of `ξ` with the Hilbert 1-morphism
induced by `G`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.TwoFibreProduct

noncomputable section

universe u

namespace AlgebraicGeometry.FiniteHilbertStack

variable {S : Scheme.{u}}
variable {X' X Y : GroupoidsOver S}

end AlgebraicGeometry.FiniteHilbertStack
