/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.CechNerve
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation
public import ReasLib.AlgebraicTopology.Cech.Nerve.Projection
public import ReasLib.AlgebraicTopology.SimplicialObject.Cartesian

/-!
# Face pre-relation of a simplicial scheme over a morphism

The morphism `j = (Y.δ 1, Y.δ 0)` of a simplicial scheme `Y` over `f.simplicialScheme`
is recorded as a `Scheme.PreRelation` on `Y _⦋0⦌` over `S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Simplicial
open Scheme.PreRelation

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)
variable {Y : SimplicialObject Scheme.{u}} (π : Y ⟶ f.simplicialScheme)

/-- The degree-`n` scheme of `Y` as an object of `Over S`, via `π` and the Čech-nerve
base projection of `f`. -/
def objOver (n : SimplexCategoryᵒᵖ) : Over S :=
  Over.mk (π.app n ≫ Arrow.cechNerve.base (Arrow.mk f) n)

end AlgebraicGeometry.Scheme.Hom
