/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicTopology.CechNerve
public import ReasLib.AlgebraicGeometry.SimplicialScheme.CechNerve
public import ReasLib.AlgebraicTopology.SimplicialObject.Cartesian

/-!
# Related points of a simplicial scheme
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Simplicial

universe u

namespace AlgebraicGeometry

/-- The set of degree-zero points related to `y` by a degree-one simplex. -/
def relatedPoints {Y : SimplicialObject Scheme.{u}} (y : Y _⦋0⦌) : Set (Y _⦋0⦌) :=
  (Y.δ (0 : Fin 2)) '' ((Y.δ (1 : Fin 2)) ⁻¹' {y})

end AlgebraicGeometry
