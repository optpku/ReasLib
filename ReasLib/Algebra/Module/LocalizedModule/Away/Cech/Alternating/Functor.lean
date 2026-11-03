/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Tensor
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalSymmetry

/-!
# Functorial alternating Cech complexes

This module makes the alternating Cech complex of a finite family of principal
localizations functorial in its coefficient module and totalizes the resulting
bicomplex with the Cech degree first.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex₂ MonoidalCategory

noncomputable section

universe u

namespace LocalizedModule.Away.Cech.Alternating

variable {A : Type u} [CommRing A] {r : ℕ}

end LocalizedModule.Away.Cech.Alternating

end
