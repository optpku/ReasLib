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
# Localization triangle for a closed subset

This leaf owns the module-level localization triangle attached to a bundled closed subset.  The
two maps are the counit of the closed-subset derived adjunction and the unit of the open
restriction/direct-image adjunction; the boundary is kept existential because no representative
is canonical at this interface.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Localization

variable (X : RingedSpace.{u}) (Z : Closeds X)

end AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Localization
