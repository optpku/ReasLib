/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.Equivalence
public import ReasLib.AlgebraicGeometry.NumericalType.Genus
public import ReasLib.AlgebraicGeometry.NumericalType.MinusOneIndex

/-!
# Minimal numerical types

A numerical type is minimal if it has no index of component genus zero
whose self-intersection equals the negative of its weight.
`NumericalType.IsMinimal` expresses this condition by excluding
`NumericalType.IsMinusOneIndex` at every index.
-/

namespace NumericalType

/-- A numerical type is minimal when none of its indices is a `(-1)`-index. -/
public def IsMinimal (T : NumericalType) : Prop :=
  ¬ ∃ i, IsMinusOneIndex T.componentGenus T.weight T.intersection i

namespace IsMinimal

end IsMinimal

namespace IsRelabeling

end IsRelabeling

end NumericalType
