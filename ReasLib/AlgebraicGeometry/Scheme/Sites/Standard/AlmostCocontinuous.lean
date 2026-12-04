/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf
public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion


/-!
# Almost cocontinuity and standard scheme sites

This module re-exports the theory of almost cocontinuous functors of sites, where
cover lifting allows arrows landing in sheaf-theoretically empty objects.
It also provides access to sheaves for extensions of standard scheme sites and
to closed immersions and their interaction with scheme covers.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.StandardTopology.Big

end AlgebraicGeometry.StandardTopology.Big
