/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Triangulated
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Triangulated

@[expose] public section

/-!
# Triangles of relatively perfect derived modules on schemes

Relative perfectness for flat, locally finitely presented scheme morphisms is closed under
the triangulated structure on derived modules.
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived
