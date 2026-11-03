/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.Affine

/-!
# McQuillan affine formal algebraic spaces

A McQuillan affine formal algebraic space admits a directed affine thickening
presentation with surjective inverse-limit projections on global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace IsMcQuillan

end IsMcQuillan

end AlgebraicGeometry
