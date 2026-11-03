/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Thickening.Comparison

/-!
# Strict morphisms of thickenings of ringed topoi

A morphism of thickenings of ringed topoi is strict when the comparison
`(f')^* 𝒥 ⟶ ℐ` is an epimorphism of `𝒪'`-modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.ChangeOfRings

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w

namespace RingedSite.ToposHom.Thickening

end RingedSite.ToposHom.Thickening
