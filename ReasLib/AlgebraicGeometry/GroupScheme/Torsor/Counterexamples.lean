/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupScheme.RepresentableTorsor
public import ReasLib.CategoryTheory.Sites.Torsor.Basic

/-!
# Imports for group scheme torsor counterexamples

This module re-exports the torsor predicate for a scheme with a group scheme
action in a standard topology, along with the category of torsors for a sheaf
of groups on a site. Both incorporate local existence of sections and simple
transitivity of the action.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.GroupScheme

end AlgebraicGeometry.GroupScheme
