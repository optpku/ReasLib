/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf

/-!
# Absolute separation on a chosen big fppf site

Affine pullback criteria for sheaves and algebraic spaces, using the canonical
`ℤ`-tensor map on global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

open scoped TensorProduct

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace ChosenBigFppfSite

namespace forallAffinePullbackAffineSurjective

end forallAffinePullbackAffineSurjective

namespace IsSeparated

end IsSeparated

end ChosenBigFppfSite

end AlgebraicGeometry
