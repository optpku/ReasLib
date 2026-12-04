/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.RepresentableTorsor
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Descent.MorphismProperty.Affine
public import ReasLib.CategoryTheory.Sites.GlobalSections.Slice
public import ReasLib.CategoryTheory.Sites.Torsor.Representability

/-!
# Representability of group scheme torsors

This module re-exports the sheaf torsor condition for represented group scheme
actions and the functor taking a sheaf torsor to its underlying sheaf of sets.
It also gathers affine descent for scheme morphisms and the passage from a
section over the identity object of a slice site to a global section.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupScheme

end AlgebraicGeometry.GroupScheme
