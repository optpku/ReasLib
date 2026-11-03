/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.LocallyQuasiCoherent

/-!
# Étale module inverse image along a 1-morphism of groupoid fibrations

A 1-morphism of categories fibred in groupoids over `(Sch/S)_fppf` induces
`f^* = f⁻¹` on étale modules by `SheafOfModules.pushforward` along the
coefficient map `𝒪_X ⟶ f⁻¹ 𝒪_Y`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

variable {X Y : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
