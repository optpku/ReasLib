/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Total
public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Total
public import ReasLib.AlgebraicGeometry.ChowGroup.Relative.Cycle

/-!
# Imports for regular immersions and Chow intersections

This module brings together the Gysin theory of regular immersions and the imports for
intersection on total Chow groups over a field. It also re-exports the cycle prerequisites
for relative Chow groups, including fundamental and associated cycles.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Total

variable {k : Type u} [Field k]

end AlgebraicGeometry.ChowGroup.Total
