/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus.Localization
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive Localizers for Bounded-Above Termwise Complexes

This file records the additive structure carried by the canonical inclusions used to localize
bounded-above termwise complexes. Named instances keep downstream resolution constructions from
depending on unfolding the localizer-morphism constructors.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.Minus

variable (A : Type u) [Category.{v} A] [Preadditive A] [CategoryWithHomology A]

namespace TermsIn

end TermsIn

variable (P : ObjectProperty A)

end CochainComplex.Minus
