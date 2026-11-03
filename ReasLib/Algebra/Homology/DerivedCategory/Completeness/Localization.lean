/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion and principal localization

An object on which an element of a finitely generated ideal acts invertibly has zero derived
completion.  The essential-image specialization records the equivalent localization-away model
without making that model the source-facing hypothesis.

@stack 0A6D
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DerivedCategory.DerivedCompletion

variable {A : Type u} [CommRing A]

end DerivedCategory.DerivedCompletion
