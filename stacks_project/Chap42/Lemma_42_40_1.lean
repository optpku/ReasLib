/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.ExactSequence

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.ChernClass.Theory

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]
variable  (E F : X.Modules) (r : ℕ)
variable [hE : Scheme.Modules.IsFiniteLocallyFreeOfRank r E]
variable [hF : Scheme.Modules.IsFiniteLocallyFreeOfRank (r - 1) F]
variable (ι : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ E) (q : E ⟶ F)
variable (hzero : ι ≫ q = 0) (hshort : (ShortComplex.mk ι q hzero).ShortExact)

/- Lemma 42.40.1 (1): In a short exact sequence `0 ⟶ 𝒪_X ⟶ E ⟶ F ⟶ 0`
with `E` of rank `r` and `F` of rank `r - 1`, the top Chern component of `E` vanishes. -/

/- Lemma 42.40.1 (2): In a short exact sequence `0 ⟶ 𝒪_X ⟶ E ⟶ F ⟶ 0`
with `E` of rank `r` and `F` of rank `r - 1`, the Chern components of `E` and `F`
agree in every degree below `r`. -/

end AlgebraicGeometry.ChernClass.Theory
