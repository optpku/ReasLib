/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Definition
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.Tower
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-!
# The represented Hom cone of a homotopy-colimit presentation

@stack 0CQX

A telescope presentation determines a cone from `Hom_D(X, L)` to the inverse system
`n ↦ Hom_D(K_n, L)`. This leaf owns that cone and its canonical map to the inverse limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.RepresentedHom

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor D n)] [Pretriangulated D]

/-- Precomposition with the `n`th leg of a telescope presentation, regarded as a morphism of
represented Hom groups. -/
@[stacks 0CQX]
def homConeApp {K : ℕ ⥤ D} {X : D} (P : Presentation K X) (L : D) (n : ℕ) :
    (preadditiveYoneda.obj L).obj (op X) ⟶ (tower K L).obj (op n) :=
  (preadditiveYoneda.obj L).map (P.ι n).op

end CategoryTheory.HomotopyColimit.RepresentedHom

end
