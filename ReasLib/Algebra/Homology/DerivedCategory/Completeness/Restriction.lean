/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.Ideal
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Homology
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completeness and restriction of scalars

This leaf owns the generic restriction-of-scalars bridges for localization-away vanishing and
derived completeness.  The ring map is explicit, so the statements apply beyond a chosen bundled
`Algebra` instance; chapter files can specialize it to `algebraMap A B`.

@stack 0924
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DerivedCategory

variable {A B : Type u} [CommRing A] [CommRing B]

end DerivedCategory
