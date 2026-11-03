/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Cover.Fppf.LocallySurjective

/-!
# Restriction-induced maps of quotient sheaves

Pullback of a pre-relation induces canonical maps on quotient presheaves and fppf
quotient sheaves. For pre-equivalence relations these maps are injective, and they
are isomorphisms when the restricting morphism is surjective as a map of sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

end AlgebraicGeometry.AlgebraicSpace.PreRelation
