/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck

/-!
# Cocontinuity for selected precoverages

A functor of precoverages is cocontinuous when every selected covering of an
image object is refined by the image of some selected covering of the source
object. The image family need not itself be covering in the target.
-/

@[expose] public section

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory.Functor.Precoverage

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- A functor of precoverages is cocontinuous when every selected covering of
`u.obj U` is refined by the image of some selected covering of `U`. -/
class IsCocontinuous (u : C ⥤ D) (P : _root_.CategoryTheory.Precoverage C)
    (Q : _root_.CategoryTheory.Precoverage D) : Prop where
  /-- A covering of `u.obj U` is refined by the image of a covering of `U`. -/
  exists_refinement :
    ∀ ⦃U : C⦄ {R : Presieve (u.obj U)},
      R ∈ Q (u.obj U) → ∃ S : Presieve U, S ∈ P U ∧ (S.map u).FactorsThru R

namespace IsCocontinuous

variable {P : _root_.CategoryTheory.Precoverage C}
variable {Q : _root_.CategoryTheory.Precoverage D} {u : C ⥤ D}

end IsCocontinuous

end CategoryTheory.Functor.Precoverage
