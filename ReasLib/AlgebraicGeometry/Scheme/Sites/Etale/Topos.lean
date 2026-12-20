/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.AlgebraicGeometry.Sites.Etale

/-!
# The small étale topos of a scheme

The small étale site of a scheme has étale schemes over it as objects and jointly
surjective étale families as covers. The abbreviation `SmallEtaleTopos S`
denotes the category of set-valued sheaves on this site for `S`, with the
universe of the values left as a parameter.
-/

@[expose] public section

universe u w

namespace AlgebraicGeometry.Scheme

/-- The category of `Type w`-valued sheaves on the small étale site of `S`. -/
abbrev SmallEtaleTopos (S : Scheme.{u}) :=
  CategoryTheory.Sheaf S.smallEtaleTopology (Type w)

end AlgebraicGeometry.Scheme
