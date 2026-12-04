/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Reduction.Map
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Full.Size


/-!
# Reduction and fibre products of formal algebraic spaces

This module re-exports the reduction and fibre-product modules for formal
algebraic spaces. It also exposes the size infrastructure for the full big
fppf site, where the fibre products of interest are taken.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.IsFormalAlgebraicSpace

section ChosenSite

end ChosenSite

section FullSite

variable {S : Scheme.{u}}

end FullSite

end AlgebraicGeometry.IsFormalAlgebraicSpace
