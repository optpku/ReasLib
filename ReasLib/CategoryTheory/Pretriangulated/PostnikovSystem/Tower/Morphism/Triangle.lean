/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Morphism.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Triangle

/-!
# Stage-Triangle Morphisms of Sequential Postnikov Towers

This leaf exposes the triangle morphism induced at each stage of a tower
morphism, together with its component and functoriality API.
-/

@[expose] public section

open CategoryTheory.Pretriangulated

noncomputable section

universe v u

namespace CategoryTheory.PostnikovSystem.Tower.Hom

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]
variable {T T' T'' : Tower D}

/-- The canonical morphism between the stage triangles induced by a tower morphism. -/
@[stacks 0D8Z]
def triangleMorphism (f : Hom T T') (n : ℕ) :
    T.triangle n ⟶ T'.triangle n :=
  Triangle.homMk _ _ (f.yMap (n + 1)) (f.xMap (n + 1)) (f.yMap n)
    (f.comm_toX n.succ).w (f.comm_toNext n).w (f.comm_connecting n).w

end CategoryTheory.PostnikovSystem.Tower.Hom
