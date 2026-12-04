/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Crystalline.Base
public import ReasLib.AlgebraicGeometry.Crystalline.Module.Sections
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Objectwise cohomology for the affine crystalline setting

This module re-exports crystalline base and module section constructions together
with objectwise sheaf cohomology. The objectwise cohomology functor evaluates
degree-`i` cohomology over a fixed object of a site.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Crystalline

end AlgebraicGeometry.Scheme.Crystalline
