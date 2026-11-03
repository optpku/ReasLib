/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.Profinite.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Grothendieck
public import ReasLib.CategoryTheory.Sites.Cohomology.Exact
public import ReasLib.Topology.Sheaf.GlobalSections.Profinite
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology of profinite spaces

This file specializes exactness of profinite global sections to both objectwise cohomology on the
top open and canonical global cohomology.  The source-facing statement uses the bundled
`Profinite`; class-based companions apply directly to any suitably structured `TopCat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology.Profinite

end TopCat.Sheaf.Cohomology.Profinite
