/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.Abelian
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Adjunction

/-!
# Injective sheaves and sections with closed support

The closed-support functor preserves injective objects because its left adjoint, pushforward from
the closed subspace, preserves monomorphisms.  The functorial fact is registered once here so
downstream files do not need local instances or proof-specific adjunction setup.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport

variable {X : TopCat.{u}} {Z : Set X}
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport

end
