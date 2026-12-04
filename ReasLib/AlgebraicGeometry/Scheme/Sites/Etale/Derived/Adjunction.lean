/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Exactness
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive

/-!
# Adjunction tools for étale derived categories

This module re-exports the comparison between the small and big étale sites,
the machinery for passing adjunctions to derived categories, and the exactness
and additivity tools for functors on sheaves associated to morphisms of sites.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

end AlgebraicGeometry.Scheme.Etale.SmallToBig
