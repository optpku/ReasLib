/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Shift.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Represented Hom towers for sequential diagrams

@stack 0CQX

This leaf owns the inverse systems `n ↦ Hom_D(K_n, L)` and
`n ↦ Hom_D(K_n, L[-1])`, together with their transition and target-functoriality API.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.RepresentedHom

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- The inverse system `n ↦ Hom_D(K_n, L)` attached to a sequential diagram. -/
@[stacks 0CQX]
abbrev tower (K : ℕ ⥤ D) (L : D) : SequentialInverseSystem AddCommGrpCat :=
  K.op ⋙ preadditiveYoneda.obj L

/-- Postcomposition with `f : L ⟶ M` gives a morphism of represented Hom towers. -/
@[stacks 0CQX]
def towerMap (K : ℕ ⥤ D) {L M : D} (f : L ⟶ M) :
    tower K L ⟶ tower K M :=
  Functor.whiskerLeft K.op (preadditiveYoneda.map f)

section Shift

variable [HasShift D ℤ]

/-- The shifted inverse system `n ↦ Hom_D(K_n, L[-1])` controlling the first derived-limit
term of the represented Hom sequence. -/
@[stacks 0CQX]
abbrev shiftedTower (K : ℕ ⥤ D) (L : D) : SequentialInverseSystem AddCommGrpCat :=
  tower K (L⟦(-1 : ℤ)⟧)

/-- The shift of a target morphism gives a morphism of shifted represented Hom towers. -/
@[stacks 0CQX]
abbrev shiftedTowerMap (K : ℕ ⥤ D) {L M : D} (f : L ⟶ M) :
    shiftedTower K L ⟶ shiftedTower K M :=
  towerMap K ((shiftFunctor D (-1 : ℤ)).map f)

end Shift

end CategoryTheory.HomotopyColimit.RepresentedHom

end
