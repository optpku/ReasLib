/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.RelativeRestriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension

/-!
# Relative Tor-amplitude on ringed spaces

For a morphism of ringed spaces `f : X ⟶ S`, this module re-exports restriction of scalars
from `𝒪_X` to the inverse-image structure sheaf `f⁻¹𝒪_S` on `X`. It also re-exports the
Tor-amplitude API for ringed spaces, which expresses cohomological bounds on derived
tensor products with module sheaves placed in degree zero.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X S : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
