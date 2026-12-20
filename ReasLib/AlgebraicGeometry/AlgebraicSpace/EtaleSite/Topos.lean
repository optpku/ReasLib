/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite
public import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# The small étale topos of an algebraic space

For an algebraic space `X`, `AlgebraicGeometry.AlgebraicSpace.SmallEtale.topos X`
is the category of set-valued sheaves on the small étale site of `X`. The site
has schemes equipped with étale maps to `X` as its objects, and the sheaf
condition is taken with respect to its étale topology. The universe of the
values of the sheaves is a separate parameter.
-/

@[expose] public section

universe u w

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale

/-- The small étale topos of an algebraic space is the category of set-valued sheaves
on its small étale site of scheme charts. -/
abbrev topos {S : Scheme.{u}} (X : AlgebraicSpace S) :=
  CategoryTheory.Sheaf (topology X) (Type w)

end AlgebraicGeometry.AlgebraicSpace.SmallEtale
