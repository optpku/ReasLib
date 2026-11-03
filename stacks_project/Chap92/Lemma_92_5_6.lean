/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.PolynomialSite.ChangeOfRings
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CommAlgCat.Over.Polynomial.Site
open scoped CategoryTheory

universe u

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [HasColimitsOfShape (Algebra.PolynomialSite A B)ᵒᵖ AddCommGrpCat.{u + 1}]

/- Lemma 92.5.6. For every module F over the polynomial structure sheaf,
Lπ!(F) = Lπ!(Li^* F) = Lπ!(F ⊗_O^L underline{B}) in D(Ab).
Here Li^* and derived tensor denote the same canonical extension of scalars
along the augmentation O → underline{B}. -/

