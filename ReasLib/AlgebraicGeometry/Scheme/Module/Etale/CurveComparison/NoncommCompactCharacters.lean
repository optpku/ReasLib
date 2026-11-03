/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCharacters

@[expose] public section
open CategoryTheory Opposite
noncomputable section
universe u

namespace NoncommCompactCharacters
variable (R : Type u) [Ring R] [Finite R]
variable (M : ModuleCat.{u} R)

end NoncommCompactCharacters
