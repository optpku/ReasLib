/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import ReasLib.CategoryTheory.Homology.Homotopy.CochainShift
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies Between Degreewise-Split Cochain Connecting Maps

Changing a degreewise splitting changes the associated cochain connecting morphism by a
homotopy whose components are the negatives of the section corrections.
-/

@[expose] public section

open CategoryTheory HomologicalComplex

universe v u

namespace CochainComplex

open HomComplex

noncomputable section

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace DegreewiseSplit.Homotopy

/-- The degree `-1` cochain determined by the negatives of a family of section corrections. -/
def cochain (S : ShortComplex (CochainComplex C ℤ))
    (h : ∀ n : ℤ, (S.degreewise n).X₃ ⟶ (S.degreewise n).X₁) :
    Cochain S.X₃ (S.X₁⟦(1 : ℤ)⟧) (-1) :=
  Cochain.mk fun p q hpq ↦
    (-h p) ≫ (S.X₁.shiftFunctorObjXIso 1 q p ((sub_eq_iff_eq_add).mp hpq)).inv

end DegreewiseSplit.Homotopy

end

end CochainComplex
