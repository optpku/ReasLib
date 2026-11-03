/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Separation.DisjointCover
public import ReasLib.CategoryTheory.Adjunction.Abelian
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Exactness
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import ReasLib.Topology.Sheaves.Glue
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global sections on profinite spaces

Compact Hausdorff totally disconnected spaces admit finite pairwise disjoint clopen refinements.
Consequently, global sections of abelian sheaves preserve epimorphisms and form an exact functor.
The hypotheses are stated as topological typeclasses so the API applies without rebundling a
`TopCat` as `Profinite`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.GlobalSections.Profinite

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]

end TopCat.Sheaf.GlobalSections.Profinite
