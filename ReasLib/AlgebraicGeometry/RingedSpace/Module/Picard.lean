/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Picard

/-!
# Picard group of a ringed space

The Picard group `Pic(X)` is the group of isomorphism classes of invertible `𝒪_X`-modules
under tensor product. It is the ringed-space specialization of
`SheafOfModules.RingedSite.PicardGroup`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace Modules

end Modules

namespace PicardGroup

end PicardGroup

/-- The Picard group `Pic(X)` of a ringed space: the group of isomorphism classes of
invertible `𝒪_X`-modules under tensor product. -/
scoped[RingedSpacePicard] notation:max "Pic(" X ")" =>
  AlgebraicGeometry.RingedSpace.PicardGroup X

end AlgebraicGeometry.RingedSpace
