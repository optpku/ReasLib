/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.LinearTwo
public import ReasLib.AlgebraicGeometry.NumericalType.LinearThree
public import ReasLib.AlgebraicGeometry.NumericalType.LinearFour
public import ReasLib.AlgebraicGeometry.NumericalType.LinearFive
public import ReasLib.AlgebraicGeometry.NumericalType.LinearChain
public import ReasLib.AlgebraicGeometry.NumericalType.ForkedChain
public import ReasLib.AlgebraicGeometry.NumericalType.ForkedFour
public import ReasLib.AlgebraicGeometry.NumericalType.ForkedFive
public import ReasLib.AlgebraicGeometry.NumericalType.ForkedSix
public import ReasLib.AlgebraicGeometry.NumericalType.ForkedSeven
public import ReasLib.AlgebraicGeometry.NumericalType.ForkedEight

/-!
# Linear and forked configurations in numerical types

This module brings together weighted path configurations and several finite
forked configurations. The predicate `NumericalType.IsForkedChainConfiguration`
describes a path with a final vertex attached two positions back in the vertex
ordering. All selected vertices have the same weight. The intersection
between distinct selected vertices equals that weight along edges and is
zero elsewhere.
-/

@[expose] public section

namespace NumericalType

/-- The generic forked-chain configuration on an embedding of `t + 1` vertices. -/
public structure IsForkedChainConfiguration (T : NumericalType) {t : ℕ}
    (v : Fin (t + 1) ↪ Fin T.n) : Prop where
  /-- Every selected vertex has the same weight as the first one. -/
  weight_eq : ∀ r, T.weight (v r) = T.weight (v 0)
  /-- Every forked-chain edge has intersection equal to the common weight. -/
  edge_intersection : ∀ r s, IsForkEdge t r s →
    T.intersection (v r) (v s) = T.weight (v 0)
  /-- Every other lower-triangular intersection is zero. -/
  other_intersection : ∀ r s, s < r → ¬ IsForkEdge t s r →
    T.intersection (v r) (v s) = 0

namespace IsForkedChainConfiguration

end IsForkedChainConfiguration

end NumericalType
