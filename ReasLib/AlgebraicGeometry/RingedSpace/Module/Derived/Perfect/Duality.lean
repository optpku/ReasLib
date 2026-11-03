/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed-monoidal duals of perfect complexes

This leaf contains consequences that require a chosen closed structure.  The characterization
of perfect objects by right dualizability lives in `Perfect.Dualizable`, so downstream users do
not acquire an internal-Hom assumption merely to use the tensor-duality API.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
