/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AlgebraicSpaceColimit
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.QuasiSeparated
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Reduction

/-!
# Thickening presentations of formal algebraic spaces

A quasi-compact quasi-separated formal algebraic space is isomorphic, as an
fppf sheaf, to a directed colimit of algebraic spaces along thickening
transitions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite
open AlgebraicGeometry.IsFormalAlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.IsFormalAlgebraicSpace

end AlgebraicGeometry.IsFormalAlgebraicSpace
