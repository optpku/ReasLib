/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.LocallyFiniteSum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.LocallyFiniteSum
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom
open Function Set Topology TopologicalSpace

universe u v

/- Remark 82.15.3: In Situation 82.2.1, boundary presentations supported on
locally finite closed sets give rational equivalence of the locally finite
sums. Individual rational equivalences do not by themselves supply a jointly
locally finite presentation, so passing to sums requires this additional
justification; no counterexample is asserted. -/

#check (AlgebraicGeometry.AlgebraicCycle.geometricSupport :
  ∀ {Y : Type u} [TopologicalSpace Y] {R : Type v} [Zero R],
    Function.locallyFinsupp Y R → Set Y)

