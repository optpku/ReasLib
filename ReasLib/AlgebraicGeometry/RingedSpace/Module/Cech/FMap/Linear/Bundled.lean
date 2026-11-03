/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cech.FMap.Linear
public import ReasLib.Topology.OpenCover.Refinement
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module-linear Cech maps for bundled open covers

This leaf is the short-parameter interface to `ModuleCech.FMap.Linear`.  A source cover `𝒰`
and a target cover `𝒱` carry their covering proofs, while a refinement
`𝒱.comap f.hom.base.hom ⟶ 𝒰` carries both the selected index map and all containment conditions.
The resulting maps therefore require no separate index types, families, supremum equalities, or
raw refinement predicate.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCech.FMap.Linear.Bundled

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleCech.FMap.Linear.Bundled
