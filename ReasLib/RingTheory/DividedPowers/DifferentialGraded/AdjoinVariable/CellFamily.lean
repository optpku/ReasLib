/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Family
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Predifferential.Even
public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.AdjoinVariable.Predifferential.Odd

/-!
# Canonical cells as singleton adjoining families

This integration leaf equips the explicit odd and even one-cell models with their canonical
graded presentations.  It then exposes each cell as a `Unit`-indexed `Family`, without making the
generic family layer depend on either parity-specific coefficient model.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

namespace DividedPowerChainAlgebra.Adjoin.Odd

variable {R : Type u} [CommRing R]

end DividedPowerChainAlgebra.Adjoin.Odd

namespace DividedPowerChainAlgebra.Adjoin.Even

variable {R : Type u} [CommRing R]

end DividedPowerChainAlgebra.Adjoin.Even
