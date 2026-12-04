/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactModule
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCharacters

/-!
# Compact modules and character groups

Re-exports the category of compact Hausdorff left modules and its continuous group
actions. The character constructions include the finite subgroup of `ℚ/ℤ` annihilated
by a given positive integer, evaluation of characters, and precomposition along module maps.
-/

@[expose] public section
open CategoryTheory Opposite
noncomputable section
universe u

namespace NoncommCompactCharacters
variable (R : Type u) [Ring R] [Finite R]
variable (M : ModuleCat.{u} R)

end NoncommCompactCharacters
