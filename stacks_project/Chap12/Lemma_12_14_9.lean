/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.Homotopy.CochainShift
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {A B : CochainComplex C ℤ} (a b : A ⟶ B)

/- Lemma 12.14.9: self-homotopies of a cochain map `a : A ⟶ B` are canonically equivalent to
maps `A ⟶ B⟦-1⟧`. -/

/- Lemma 12.14.9: homotopies between two cochain maps are either empty or form a principal
homogeneous space under the additive group of maps into the shifted target. -/

