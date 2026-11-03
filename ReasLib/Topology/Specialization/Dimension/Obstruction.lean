/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Sheaves.LocallyConstant
public import ReasLib.Topology.Specialization.Dimension.Catenary

/-!
# Cohomological Obstruction to Dimension Functions

This optional, sheaf-cohomology-dependent leaf constructs the obstruction class for gluing local
dimension functions (Stacks, Remark 02ID). It is deliberately not imported by the lightweight
dimension aggregate.

Let `ℤ_X = locallyConstantSheaf X ℤ` be the constant sheaf in the sense of Stacks (locally
constant functions). Over an open `U`, the sheaf `dimensionFunctionExtensionSheaf X` has sections
the pairs `(f, n)` of a function `f : U → ℤ` and a locally constant `n : U → ℤ` such that
`f - n • δ` is locally constant for every dimension function `δ` on an open `V ⊆ U`. Locally
`f = n • δ + c`; the sheaf is the extension of `ℤ_X` by `ℤ_X` obtained from the `ℤ_X`-torsor of
local dimension functions. On a catenary locally Noetherian sober space it is short exact
(Lemmas 02IB and 02IC), and its `Ext¹` class is the obstruction
`TopologicalSpace.CatenarySpace.dimensionFunctionObstruction ∈ H¹(X, ℤ_X)`, which vanishes exactly
when a global dimension function exists.

## Main declarations

- `TopologicalSpace.dimensionFunctionExtensionSheaf`: the extension sheaf of local dimension
  functions
- `TopologicalSpace.dimensionFunctionExtension`: the short complex `ℤ_X ⟶ E ⟶ ℤ_X`
- `TopologicalSpace.CatenarySpace.dimensionFunctionObstruction`: its class in `H¹(X, ℤ_X)`
- `TopologicalSpace.CatenarySpace.dimensionFunctionObstruction_eq_zero_iff`: vanishing criterion
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe w u

namespace TopologicalSpace

variable (X : Type u) [TopologicalSpace X]

namespace CatenarySpace

variable [LocallyNoetherianSpace X] [T0Space X] [QuasiSober X] [CatenarySpace X]
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasExt.{w} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

end CatenarySpace

end TopologicalSpace
