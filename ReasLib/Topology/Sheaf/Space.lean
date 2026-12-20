/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Sheaves on a topological space

The open subsets of a topological space form a site whose coverings are ordinary open covers.
For a topological space `X` and a category `C`, this module records the definitional equality
between the category `X.Sheaf C` of `C`-valued sheaves on `X` and the category of sheaves
for the Grothendieck topology on its opens.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u v w

namespace TopCat

variable (X : TopCat.{u}) (C : Type v) [Category.{w} C]

/-- The topological-space sheaf category is the sheaf category on the opens Grothendieck
topology. -/
theorem sheaf_eq_siteSheaf :
    X.Sheaf C = CategoryTheory.Sheaf (Opens.grothendieckTopology X) C := rfl

end TopCat

end
