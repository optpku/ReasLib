/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full

/-!
# Chosen fppf algebraic spaces and functors of points

The full chosen presentation `ChosenBigFppfSite.full` has all schemes as
carrier, so its slice over `S` is `Over S` and its slice topology is the
ordinary big fppf topology (`ChosenBigFppfSite.full_bigTopology`). Its sheaves
take values in `Type (u + 1)`, so an fppf sheaf of `Type u`-valued functors of
points is compared with it by `ULift`.

Under this comparison the chosen-site notion
`ChosenBigFppfSite.IsAlgebraicSpace` corresponds to the canonical class
`AlgebraicSpace.IsAlgebraicSpace` of Stacks, Definition 025Y.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ChosenBigFppfSite

end AlgebraicGeometry.ChosenBigFppfSite
