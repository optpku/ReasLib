/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Over.Topos
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.Site
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Slice-site functors for the big ph site

This module re-exports the imports of the big ph site module together with
the general theory of sheaf functors on slice sites. That theory includes the
adjunction between postcomposition and pullback on slice categories and the
induced functors on sheaves under the relevant site hypotheses. This module
also re-exports limits and colimits in the category of types.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Ph.Big

end AlgebraicGeometry.AlgebraicSpace.Ph.Big
