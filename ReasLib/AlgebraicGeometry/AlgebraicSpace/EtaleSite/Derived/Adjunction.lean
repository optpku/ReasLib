/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Exactness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization

/-!
# Small-to-big étale derived adjunction of algebraic spaces

The morphism of topoi `π_X : Sh((Spaces/X)_étale) ⟶ Sh(X_étale)` is induced by
relocalization `smallEtaleSite X ⥤ Over X`. The abelian-sheaf
adjunction `π_X⁻¹ ⊣ π_{X,*}` induces an exact derived adjunction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig

end AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
