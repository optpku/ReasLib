/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.CategoryTheory.Sites.AlgebraicSheaf
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous

/-!
# Etale refinements of smooth covers

This leaf compares the big etale and smooth selected-cover sites over a
scheme.  It keeps topology comparison separate from selected-family
refinement and from the counterexample to reverse continuity.
-/

@[expose] public section

open CategoryTheory SemiRepresentableFamily.Over

universe u

namespace AlgebraicGeometry.Scheme.Etale

end AlgebraicGeometry.Scheme.Etale
