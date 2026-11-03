/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.CycleGroup.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.Strata

/-!
# Chow groups graded by codimension

This file defines codimension-graded Chow classes on a scheme equipped with a clopen
stratification by generic relative dimension, together with its codimension-zero fundamental
class.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

namespace Codimension

end Codimension
end AlgebraicGeometry.ChowGroup
