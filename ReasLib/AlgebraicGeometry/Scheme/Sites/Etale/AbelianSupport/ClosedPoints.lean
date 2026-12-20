/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianSupport
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import Mathlib.Topology.JacobsonSpace

/-!
# Abelian étale sheaves supported on closed points

`supportSubsetClosedPoints` is the property of an abelian sheaf on the small
étale site of a scheme whose support is contained in the set of closed points
of the scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

/-- The object property of abelian sheaves on the small étale site whose support is contained
in the closed points of the scheme. -/
abbrev supportSubsetClosedPoints (X : Scheme.{u}) :
    ObjectProperty (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  fun F ↦ abelianSheafSupport F ⊆ closedPoints X

end AlgebraicGeometry.Scheme.Etale

end
