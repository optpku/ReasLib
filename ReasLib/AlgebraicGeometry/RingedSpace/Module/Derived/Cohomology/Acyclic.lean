/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Presheaf
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basiswise acyclic cohomology sheaves on a ringed space

Basiswise acyclicity is expressed both by open cohomology with its natural module structure
and by ordinary cohomology of the underlying additive sheaves. The additive-sheaf formulation
uses an explicit `HasExt` instance.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology.Basis

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Cohomology.Basis

end
