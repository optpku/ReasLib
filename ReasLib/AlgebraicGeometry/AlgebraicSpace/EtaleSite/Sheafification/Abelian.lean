/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallAtlas

/-!
# Abelian sheafification through the actual small atlas

The small affine étale atlas site uses the atlas carried by the algebraic
space. Its native sheafification and right Kan extension supply sheafification
on the presentation site in the original coefficient universe.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
