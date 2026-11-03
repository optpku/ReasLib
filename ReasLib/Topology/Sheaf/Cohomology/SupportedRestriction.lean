/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Cohomology.Restriction
public import ReasLib.Topology.Sheaf.Cohomology.ClosedEmbedding
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Supported

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TopCat.Sheaf.ClosedSubset.SectionsWithSupport

noncomputable section

universe u

namespace TopCat.Sheaf.Cohomology

variable {X : TopCat.{u}} {Z : Set X}

end TopCat.Sheaf.Cohomology
