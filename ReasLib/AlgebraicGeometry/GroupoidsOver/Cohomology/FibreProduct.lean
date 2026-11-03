/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import ReasLib.CategoryTheory.Fibered.Groupoids.YonedaPushforward
public import ReasLib.CategoryTheory.Sites.AbelianSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LowerShriek
public import ReasLib.AlgebraicGeometry.GroupoidsOver.AbelianSheaf.LowerShriek
public import ReasLib.AlgebraicGeometry.AlgebraicStack.TwoFibreProduct
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Limits
public import ReasLib.AlgebraicGeometry.GroupoidsOver.HigherDirectImage

/-!
# Fibre-product cohomology on associated τ-sites

For a 1-morphism `f : X ⟶ Y` and an object `y` of `Y` lying over a scheme `V`,
the cohomology assignment is `H^i_τ` of the inverse image of a sheaf along
the projection of the Yoneda 2-fibre product `(Sch/V)_fppf ×_{y, Y} X`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor Limits FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)

/-- The fibre object of an object `y` of `Y` over the scheme `Y.p.obj y`. -/
abbrev fiberObj (y : Y.total) : Y.p.Fiber (Y.p.obj y) :=
  ⟨y, rfl⟩

variable (F : Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1}) (i : ℕ)

end AlgebraicGeometry.GroupoidsOver
