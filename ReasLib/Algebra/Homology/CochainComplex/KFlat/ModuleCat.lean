/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Relative
public import ReasLib.Algebra.Homology.CochainComplex.TensorProduct.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat complexes over a commutative ring

The ambient monoidal structure on `ModuleCat R` only covers modules in the universe of `R`.
This file specializes relative K-flatness to the universe-polymorphic ground tensor bifunctor.
@stack 06XZ
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace CochainComplex

variable {R : Type u} [CommRing R]

end CochainComplex
