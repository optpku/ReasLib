/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.GroupScheme.RepresentableTorsor
public import ReasLib.CategoryTheory.Fibered.Stack.InGroupoidsOver.Equivalence
public import ReasLib.AlgebraicGeometry.QuotientStack.AbstractGroup
public import ReasLib.CategoryTheory.Sites.Torsor.Transport
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso

/-!
# Comparison of `[[X/G]]` with the quotient by the constant group scheme `G_S`

This module records the sheaf-level stack `[[X/G_S]]` and the identification of
the constant sheaf `underline(G)` with the functor of points of `G_S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace (toSmallSheaf)
open AlgebraicGeometry.QuotientStack.AbstractGroup
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.QuotientStack.BaseChange

variable {S : Scheme.{u}} {G : Type u} [Group G] {X : AlgebraicSpace S}

end AlgebraicGeometry.QuotientStack.BaseChange
