/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal localization in derived module categories

This file owns the lower-truncation criterion detected by localization away
from one element and the cone of scalar multiplication.

@stack 0H84
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalizationAway

variable {R : Type u} [CommRing R]

/-- The localization away from `f` of the degree-`i` homology of a derived
`R`-module. -/
@[stacks 0H84 "localized homology away from one element"]
abbrev homology (f : R) (i : ℤ) (M : DerivedCategory (ModuleCat R)) :
    ModuleCat (Localization.Away f) :=
  ModuleCat.of (Localization.Away f)
    (LocalizedModule.Away f ((DerivedCategory.homologyFunctor (ModuleCat R) i).obj M))

end CategoryTheory.DerivedCategory.LocalizationAway
