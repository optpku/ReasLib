/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Monoidal.Grp.Center
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# Centers of group schemes

For a group scheme over a base scheme, `IsCenter` expresses that a closed subgroup scheme
represents its central generalized points. A point over a test scheme is central exactly when
it factors uniquely through the subgroup inclusion.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.GroupScheme

variable {S : Scheme.{u}} (G : Over S) [GrpObj G]

/-- A closed subgroup scheme represents the center when its inclusion uniquely receives every
central generalized point. -/
def IsCenter (K : Scheme.ClosedSubgroup G) : Prop :=
  ∀ (T : Over S) (g : T ⟶ G),
    GrpObj.IsCentral g ↔ ∃! z : T ⟶ K.left.X, z ≫ K.inclusion = g

end AlgebraicGeometry.GroupScheme
