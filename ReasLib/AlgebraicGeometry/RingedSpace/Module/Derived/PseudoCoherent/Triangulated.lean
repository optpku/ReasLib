/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.PseudoCoherent.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangles of pseudo-coherent derived modules on ringed spaces

This is the ringed-space facade for the bundled ringed-site closure API.  Its statements expose
only the triangle and the degree bounds used by downstream geometry.
-/

open CategoryTheory CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.IsMPseudoCoherent

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.IsMPseudoCoherent
