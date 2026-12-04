/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Restriction
import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.TensorSplitting.Unit

/-!
# Background for Cartier divisor Gysin classes

This module re-exports the bivariant restriction module. It also imports Chow
pullback along the unit-factor splitting of a tensor section. In such a
splitting, the zero scheme of the original section is identified with the
zero scheme used to define the first-projection pullback.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

end AlgebraicGeometry.BivariantClass
