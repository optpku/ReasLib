/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup

/-!
# The presheaf of units on the small étale site

The presheaf `unitsAddPresheaf` sends an étale scheme over `X` to the units in its
ring of global sections, with pullback of units as restriction. It regards these
multiplicative groups as additive commutative groups.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Small

/-- The additive presheaf of global units on the small etale site of a scheme `X`. -/
abbrev unitsAddPresheaf (X : Scheme.{u}) :
    X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Scheme.smallEtaleToScheme X).op ⋙
    MultiplicativeGroup.unitsFunctor ⋙ CommGrpCat.toAddCommGrp

end AlgebraicGeometry.Scheme.Etale.Small
