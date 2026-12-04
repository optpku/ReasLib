/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal.Splitting
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.Quasicoherent
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The right unit section of a group scheme

For a group object `G` over a scheme `S`, this file defines the section of the first
projection `G ×ₛ G ⟶ G` that sends `g` to `(g, e)`. Its second component is the
structure morphism to the base followed by the unit section.
-/

@[expose] public section

open CategoryTheory Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.GroupDifferentials

/-- The section of `G ⊗ G` over `G` given on points by `g ↦ (g, e)`. -/
def rightUnitSection {S : Scheme.{u}} (G : Over S) [GrpObj G] : G ⟶ G ⊗ G :=
  lift (𝟙 G) (toUnit G ≫ η[G])

end AlgebraicGeometry.Scheme.GroupDifferentials
