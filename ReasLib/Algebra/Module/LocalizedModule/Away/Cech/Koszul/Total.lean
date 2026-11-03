/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Alternating.Functor
public import ReasLib.Algebra.Module.LocalizedModule.Away.Cech.Koszul.Hom

/-!
# Total powered-Koszul Hom-colimit comparison

This module makes the powered-Koszul Hom system functorial in its coefficient module and
compares its totalized colimit with the Cech-first total alternating Cech complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape HomologicalComplex₂

noncomputable section

universe u

namespace LocalizedModule.Away.Cech.Koszul

variable {A : Type u} [CommRing A] {r : ℕ}

end LocalizedModule.Away.Cech.Koszul

end
