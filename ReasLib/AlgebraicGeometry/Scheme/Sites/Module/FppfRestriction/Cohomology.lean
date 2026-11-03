/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.FppfRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Parasitic.Cohomology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AssociatedModule.Cohomology
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise

/-!
# Cohomology under restriction from the big fppf site

This module compares objectwise cohomology on the big fppf site with
cohomology after restriction to the small Zariski or étale site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.SmallStandardTopology.FppfRestriction

end AlgebraicGeometry.SmallStandardTopology.FppfRestriction
