/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# Triangulated structure on the derived category

For an abelian category with a chosen localization of its cochain complexes at
quasi-isomorphisms, `DerivedCategory.isTriangulated` exposes the triangulated
structure on its derived category. The distinguished triangles come from
mapping-cone triangles, and the suspension is the cochain shift by one.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace DerivedCategory

/-- The derived category of an abelian category with a chosen localization
at quasi-isomorphisms is triangulated. -/
instance isTriangulated (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] :
    CategoryTheory.IsTriangulated (DerivedCategory A) := inferInstance

end DerivedCategory
