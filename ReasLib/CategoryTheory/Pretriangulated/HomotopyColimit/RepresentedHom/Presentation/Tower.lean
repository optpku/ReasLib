/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.RepresentedHom.Tower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Contravariance of represented Hom towers

A morphism of sequential diagrams acts contravariantly on represented Hom towers. Diagram
isomorphisms induce tower isomorphisms with explicit forward and inverse morphisms.
@stack 0CQX
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.RepresentedHom

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- Precomposition with a morphism of sequential diagrams gives a morphism of represented
Hom towers in the reverse direction. -/
@[stacks 0CQX]
def towerPrecomp {K L : ℕ ⥤ D} (α : K ⟶ L) (Z : D) :
    tower L Z ⟶ tower K Z :=
  Functor.whiskerRight (NatTrans.op α) (preadditiveYoneda.obj Z)

/-- A diagram isomorphism induces the contravariant isomorphism of represented Hom towers. -/
@[stacks 0CQX]
def towerPrecompIso {K L : ℕ ⥤ D} (e : K ≅ L) (Z : D) :
    tower L Z ≅ tower K Z :=
  Functor.isoWhiskerRight (NatIso.op e) (preadditiveYoneda.obj Z)

section Shift

variable [HasShift D ℤ]

/-- Precomposition with a diagram morphism gives a morphism of shifted represented Hom towers
in the reverse direction. -/
@[stacks 0CQX]
def shiftedTowerPrecomp {K L : ℕ ⥤ D} (α : K ⟶ L) (Z : D) :
    shiftedTower L Z ⟶ shiftedTower K Z :=
  Functor.whiskerRight (NatTrans.op α) (preadditiveYoneda.obj (Z⟦(-1 : ℤ)⟧))

/-- A diagram isomorphism induces the contravariant isomorphism of shifted represented Hom
towers. -/
@[stacks 0CQX]
def shiftedTowerPrecompIso {K L : ℕ ⥤ D} (e : K ≅ L) (Z : D) :
    shiftedTower L Z ≅ shiftedTower K Z :=
  Functor.isoWhiskerRight (NatIso.op e)
    (preadditiveYoneda.obj (Z⟦(-1 : ℤ)⟧))

end Shift

end CategoryTheory.HomotopyColimit.RepresentedHom

end
