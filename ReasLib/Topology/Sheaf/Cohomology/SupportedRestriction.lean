/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Cohomology.Restriction
public import ReasLib.Topology.Sheaf.Cohomology.ClosedEmbedding
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Supported

/-!
# Sheaf cohomology and restriction with closed support

This module brings together restriction to open subsets in sheaf cohomology,
comparison under direct image along a closed embedding, and constructions
for sheaves supported on a closed subset. The support constructions include
factoring a morphism through the support object when its restriction to the
open complement vanishes.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TopCat.Sheaf.ClosedSubset.SectionsWithSupport

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology

variable {X : TopCat.{u}} {Z : Set X}

end TopCat.Sheaf.Cohomology
