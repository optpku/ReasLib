/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Morphism.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Stages.Triangle

@[expose] public section

/-!
# Stage Triangles of Postnikov-System Morphisms

This file exposes the triangle morphism induced at each stage of a morphism of
finite Postnikov systems, together with its component and functoriality API.
-/

open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.PostnikovSystem.Morphism

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
variable {n : ℕ} {X X' : ComposableArrows D n}
variable {P : PostnikovSystem X} {P' : PostnikovSystem X'} {φ : X ⟶ X'}

/-- The canonical morphism between the stage triangles induced by a Postnikov-system morphism. -/
@[stacks 0D7Z]
def triangleMorphism (ψ : PostnikovSystem.Morphism P P' φ) (i : Fin n) :
    P.triangle i ⟶ P'.triangle i :=
  Triangle.homMk _ _ (ψ.yMap i.castSucc) (φ.app i.castSucc) (ψ.yMap i.succ)
    (ψ.comm_toX i.castSucc).w (ψ.comm_toNext i).w (ψ.comm_connecting i).w

end CategoryTheory.PostnikovSystem.Morphism
