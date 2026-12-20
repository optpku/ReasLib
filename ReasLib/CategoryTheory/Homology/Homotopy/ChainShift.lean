/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Homology.ChainShift
public import ReasLib.CategoryTheory.Homology.Homotopy.CochainShift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies and Shifts of Chain Complexes

Reindexing by integer negation transports the cochain self-homotopy description to chain
complexes, where self-homotopies correspond to maps into the `1`-shifted target.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace ChainComplex

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ChainCochain

namespace Homotopy

/-- The component family obtained by reindexing a chain homotopy along integer negation. -/
def toCochainHom {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy a b) (p q : ℤ) :
    ((chainToCochain C).obj A).X p ⟶ ((chainToCochain C).obj B).X q :=
  h.hom (-p) (-q)

/-- The component family obtained by transporting a reindexed cochain homotopy back to chain
degrees. -/
def toChainHom {A B : ChainComplex C ℤ} {a b : A ⟶ B}
    (h : Homotopy ((chainToCochain C).map a) ((chainToCochain C).map b))
    (i j : ℤ) : A.X i ⟶ B.X j :=
  (A.XIsoOfEq (Int.neg_neg i).symm).hom ≫ h.hom (-i) (-j) ≫
    (B.XIsoOfEq (Int.neg_neg j)).hom

end Homotopy

namespace Shift

end Shift

end ChainCochain

namespace Homotopy

end Homotopy

end

end ChainComplex
