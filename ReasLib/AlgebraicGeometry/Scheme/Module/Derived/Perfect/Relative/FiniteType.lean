/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.Relative
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

/-!
# Relative perfectness over locally finite type scheme morphisms

A derived module is perfect over a locally finite type morphism when it is pseudo-coherent
relative to the base and locally has finite Tor dimension over the inverse-image structure sheaf.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X S : Scheme.{u}}

namespace IsPerfectOver

end IsPerfectOver

namespace IsPerfectOver

end IsPerfectOver

end AlgebraicGeometry.Scheme.ModuleDerived
