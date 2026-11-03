/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Local
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

@[expose] public section

/-!
# Relative perfectness on ringed spaces

A derived `𝒪_X`-module is perfect over a morphism `f : X ⟶ S` when it is pseudo-coherent
over `𝒪_X` and its restriction to `f⁻¹𝒪_S` locally has finite Tor dimension.
-/

open AlgebraicGeometry
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X S : RingedSpace.{u}}

namespace IsPerfectOver

end IsPerfectOver

namespace IsPerfectOver

end IsPerfectOver

end AlgebraicGeometry.RingedSpace.ModuleDerived
