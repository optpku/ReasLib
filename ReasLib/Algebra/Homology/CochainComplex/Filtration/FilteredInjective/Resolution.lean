/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective
public import ReasLib.Algebra.Homology.CochainComplex.Filtration.StrictReplacement
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict Filtered-Injective Resolutions

This leaf specializes the property-neutral strict replacement datum to finite filtered objects.
It owns both the replacement of a degree-zero complex and the compatible lifting of morphisms
between such replacements.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredInjectivePlus

namespace Resolution

namespace Map

end Map

end Resolution

end FilteredInjectivePlus

end CochainComplex
