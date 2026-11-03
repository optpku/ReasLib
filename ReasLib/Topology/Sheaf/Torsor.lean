/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Torsor.GlobalSections
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Torsors on topological spaces

This leaf specializes the site-generic torsor API to the opens site of a
topological space.  It exposes the local-section formulation used by
geometric applications without making the generic `CategoryTheory.Sheaf.Torsor`
depend on a point-set topology.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace CategoryTheory.Sheaf.Torsor

variable {X : TopCat.{u}}
variable {G : X.Sheaf GrpCat.{u}}

end CategoryTheory.Sheaf.Torsor
