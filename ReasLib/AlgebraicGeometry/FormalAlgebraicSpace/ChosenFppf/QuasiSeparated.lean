/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.QuasiCompact

/-!
# Quasi-separated formal algebraic spaces

A formal algebraic space is quasi-separated when maps from sheafified affine
representables have quasi-compact fibre product, equivalently when the
reduction is a quasi-separated algebraic space.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsQuasiSeparatedFormalAlgebraicSpace

end IsQuasiSeparatedFormalAlgebraicSpace

end AlgebraicGeometry
