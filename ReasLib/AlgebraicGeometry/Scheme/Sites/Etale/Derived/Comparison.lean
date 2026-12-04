/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig
public import ReasLib.CategoryTheory.Sites.Derived.InverseImage
public import ReasLib.CategoryTheory.Sites.Derived.SectionsComparison
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Exactness
public import ReasLib.CategoryTheory.Sites.Over.Derived.Unbounded

/-!
# Derived comparison tools for étale sites

This module collects the comparison between restriction to the small étale site
and base change on the big étale slices. It also re-exports derived inverse image
for abelian sheaves, the sections comparisons for continuous functors of sites,
and the unbounded derived functor framework on slice sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.Derived

variable {S T : Scheme.{u}}

end AlgebraicGeometry.Scheme.Etale.Derived

end
