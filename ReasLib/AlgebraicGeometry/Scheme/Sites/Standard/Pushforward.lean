/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.AlmostCocontinuous
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Colimits
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Exactness


/-!
# Sheaf pushforward for standard scheme sites

This module re-exports continuity and almost cocontinuity for standard scheme
sites, together with the colimit and exactness theory for pushforward along
almost cocontinuous functors. In the general site theory, almost cocontinuity
gives exactness of continuous pushforward for additive and module sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big
