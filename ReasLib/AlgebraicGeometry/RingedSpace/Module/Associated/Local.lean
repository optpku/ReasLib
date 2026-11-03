/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Compactness.LocallyCompact
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Associated.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally associated module sheaves

This file packages the property that a module sheaf becomes associated to a module over global
sections after restriction to a neighborhood.  It provides pointwise and space-wide forms of the
property, together with the quasi-coherent criterion on spaces with compact neighborhood bases.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Topology

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Module.Associated

variable {X : RingedSpace.{u}}

namespace IsAssociatedOn

end IsAssociatedOn

namespace IsAssociatedAt

end IsAssociatedAt

namespace IsLocallyAssociated

end IsLocallyAssociated

end AlgebraicGeometry.RingedSpace.Module.Associated
