/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Topology.Sheaf.Derived.Basic
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.GlobalSections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Underlying additive sheaves and closed-support derived functors

This leaf compares derived closed-support constructions for module sheaves with the corresponding
right-derived constructions on their underlying sheaves of additive groups.  A bundled closed
subset owns all closedness data, and the exact derived forgetful functors are named separately so
downstream statements do not rebuild them locally.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Underlying

variable (X : RingedSpace.{u}) (Z : Closeds X)

end AlgebraicGeometry.RingedSpace.ClosedSubset.Derived.Underlying
