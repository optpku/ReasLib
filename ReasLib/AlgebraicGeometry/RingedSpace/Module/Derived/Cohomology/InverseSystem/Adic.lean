/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.InverseSystem
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion
public import ReasLib.RingTheory.Ideal.Principal
public import ReasLib.RingTheory.Topology.Adic.InverseLimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic limits of cohomology towers

The cohomology tower of a principal torsion inverse system has ideal-power projection kernels.
This packages the cohomological input independently of a chapter and delegates the resulting
topology comparison to the generic `SequentialInverseSystem.HasAdicKernels` API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.SequentialInverseSystem
open scoped PrincipalIdeal

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleCohomology

end AlgebraicGeometry.RingedSpace.ModuleCohomology
