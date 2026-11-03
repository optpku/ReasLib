/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Pushforward.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed support of derived pushforward from a disjoint open

For a bundled closed subset `Z` and an open `U` contained in its complement, this leaf records
the vanishing of derived sections with support in `Z` after derived pushforward from `U`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.OpenPushforward

variable (X : RingedSpace.{u}) (U : Opens X.carrier) (Z : Closeds X)

end AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.OpenPushforward
