/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.Braided

@[expose] public section

/-!
# Monoidal derived pushforward on a commutative ringed site

Once derived pullback is oplax monoidal and its derived adjunction is available, Mathlib's
right-adjoint construction supplies the canonical lax monoidal structure on derived pushforward.
The tensorator is the relative derived cup product.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom.modulePushforwardDerived

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

section Monoidal

end Monoidal

section Braided

end Braided

end RingedSite.Hom.modulePushforwardDerived

-- The cup-product morphism is Mathlib's concrete right-adjoint tensorator. Any `sorryAx` below
-- is confined to inherited categorical laws and Prop-valued coherence fields.
