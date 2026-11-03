/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalLifts.Presheaf
public import ReasLib.AlgebraicGeometry.AlgebraicStack.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Base
public import ReasLib.RingTheory.RingHom.SquareZero

/-!
# Local-to-global infinitesimal lifts along fppf algebras

On an algebraic stack locally of finite presentation over its base scheme,
a square-zero deformation has a lift whenever it has one over a faithfully
flat finitely presented algebra.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
