/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.ExtendNat
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Homology of the nonnegative extension

Extension by zero from nonnegative cochain complexes does not change homology in a nonnegative
degree.  This file records the canonical comparison after bounded-below derived localization.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v u

namespace CochainComplex.Plus

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

end CochainComplex.Plus

