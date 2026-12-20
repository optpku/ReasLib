/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Morphism.Thickening.FirstOrder

/-!
# Strict morphisms of thickenings

Strictness is the epimorphicity condition on the ideal comparison map of a
morphism of thickenings.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Thickening.Hom

/-- A morphism of thickenings is strict when its ideal comparison map is epic. -/
def IsStrict {T U : Thickening.{u}} (g : T ⟶ U) : Prop :=
  Epi (idealMap g)

end AlgebraicGeometry.RingedSpace.Thickening.Hom
