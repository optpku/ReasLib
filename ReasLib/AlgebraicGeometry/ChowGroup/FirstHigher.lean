/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import ReasLib.AlgebraicGeometry.ChowGroup.MilnorComplex

/-!
# First higher Chow groups

This file defines the first higher Chow group as the homology in the middle of the primed
Milnor complex, together with its identification with `ShortComplex.homology` and the
identification of the cokernel of the second boundary with the ordinary Chow group.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Pointwise

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (d : X → ℤ) [IsDimensionFunction d] (k : ℤ)

end AlgebraicGeometry.ChowGroup.Pointwise

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
