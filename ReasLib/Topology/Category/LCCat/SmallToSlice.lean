/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.LCCat.Sites
public import ReasLib.Topology.Sheaves.Pullback.Sections
public import ReasLib.Topology.Sheaf.ExtensionByInitial.Constant
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Sheaf
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous

/-!
# Inverse images from the small open site to a slice site

This leaf owns the source-facing model for the inverse image from the small open site of an
`LCCat` object to its localized slice sites.  The underlying presheaf is the functor of sections
of pullbacks over `⊤`; its sheaf proofs and the comparison maps are kept as separate API facts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace LCCat.SmallToSlice

variable (X : LCCat.{u})

/- The two functor-level inverse images are named here so later chapters can use the canonical
   small-to-slice data directly, without rebuilding notation around a chosen site functor. -/

/-!
The next declarations isolate the geometric comparison used by the functoriality of the
small-open site.  The TopCat owner is deliberately exposed separately: it is useful whenever a
pullback along an open embedding is compared with an inverse-image open, independently of
`LCCat`.
-/

end LCCat.SmallToSlice

end
