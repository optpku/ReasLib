/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Module.Quasicoherent
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Colimits of equivariant quasi-coherent modules

This module constructs colimits of quasi-coherent modules on a groupoid scheme by
forming the colimit of the underlying module sheaves and descending the equivariance maps.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme.QCoh

section HasColimitsOfShape

variable {S : Scheme.{u}} (G : GroupoidScheme S)
variable {J : Type u} [Category.{u} J]

/-- The object scheme of the groupoid scheme. -/
private abbrev objectScheme : Scheme.{u} := G.U.left

end HasColimitsOfShape

end AlgebraicGeometry.GroupoidScheme.QCoh
