/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology of pseudo-coherent derived modules on ringed spaces

This leaf specializes the ringed-site finiteness API and uses the canonical ringed-space
`cohomologySheaf` owner in its public statements.
-/

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.IsMPseudoCoherent

variable {X : RingedSpace.{u}} {K : ModuleDerived X} {m : ℤ}

end AlgebraicGeometry.RingedSpace.ModuleDerived.IsMPseudoCoherent
