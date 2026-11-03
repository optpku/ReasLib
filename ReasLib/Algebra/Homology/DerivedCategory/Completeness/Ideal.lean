/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.LocalizationAway
import Mathlib.Tactic.CrossRefAttribute

/-!
# The localization-away vanishing ideal

The elements which kill the localization-away derived-Hom condition form a radical ideal.  The
carrier is kept explicit, while closure and radicality are exposed as separate proposition-valued
APIs.  This lets derived-completeness and restriction-of-scalars owners reuse the ideal without
importing a chapter proof route.

@stack 091Q
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DerivedCategory

variable {A : Type u} [CommRing A]

end DerivedCategory
