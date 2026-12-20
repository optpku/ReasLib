/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Extension.Standard.Sheaf

/-!
# Topoi of standard scheme sites

`StandardTopology.BigTopos τ S` is the category of type-valued sheaves on the
big site of a scheme `S` for the chosen standard topology `τ`. Its objects are
sheaves for `overTopology τ S` on the category of schemes over `S`.
-/

@[expose] public section

universe u w

namespace AlgebraicGeometry.StandardTopology

/-- The category of `Type w`-valued sheaves on the big `τ` site of `S`. -/
abbrev BigTopos (τ : StandardTopology) (S : Scheme.{u}) :=
  CategoryTheory.Sheaf (overTopology τ S) (Type w)

end AlgebraicGeometry.StandardTopology
