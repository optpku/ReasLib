/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.TwistedHom
import stacks_project.Chap28.«28_17_1_1»
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}
variable (L : X.Modules) 
variable (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/- 28.17.2.1: The localization of
`⨁ n : ℤ, (F ⟶ G ⊗ (L ^⊗ n))` at the degree-one section `s` maps canonically to the
morphisms from `F` to `G` on the nonvanishing open of `s`. -/

end AlgebraicGeometry.Scheme.Modules
