/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Equidimensional
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.NewUpperShriek.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingModule

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.ModuleDerived.InternalHom
open AlgebraicGeometry.Scheme

noncomputable section

universe u

/- Example 48.22.2 (1): if `X` is an equidimensional scheme of finite type over a field
`k`, and `ωX` is a dualizing complex normalized relative to the affine image of `k[0]`,
then `H^{-dim(X)}(ωX)` is a dualizing module on `X`. -/

/- Example 48.22.2 (2): for a finite-type separated scheme over `k`, the normalized
dualizing complex agrees with upper shriek of the base complex `k[0]`. -/

/- Example 48.22.2 (3): for a proper scheme over a local Noetherian base, the canonical
quasicoherent right-adjoint value is the proper specialization of Example 48.22.1. -/

