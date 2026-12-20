/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalObjectSystem
public import ReasLib.CategoryTheory.Fibered.Fiber.Restriction

/-!
# Hom comparisons for formal object systems

Restriction from the limiting spectrum gives compatible families of stage
morphisms. These families have explicit identity and composition operations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor.Fiber

noncomputable section

universe u v w

namespace AlgebraicGeometry.FormalObjectSystem

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C] {p : C ⥤ Over S}
variable (ξ : FormalObjectSystem p)

/-- The successor morphism `Spec(R_n) ⟶ Spec(R_{n+1})` in `Over S`. -/
def stageStep (n : ℕ) : ξ.stageOver n ⟶ ξ.stageOver (n + 1) :=
  Over.homMk (Spec.map (ξ.ringSystem.stepMap n)) (ξ.step_comp n)

variable [p.IsFibered]

namespace CompatibleStageHom

end CompatibleStageHom

end AlgebraicGeometry.FormalObjectSystem
