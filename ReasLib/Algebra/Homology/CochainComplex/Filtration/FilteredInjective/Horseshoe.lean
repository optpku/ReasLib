/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Filtration.FilteredInjective
public import ReasLib.CategoryTheory.Filtration.Complex.Finite
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Horseshoes of Filtered-Injective Complexes

This module owns the data supplied by a horseshoe construction for finite filtered objects.
It is stated in the bounded-below, termwise filtered-injective category so that applications do
not rebuild the same middle complex, lower row, and comparison diagram from an existential.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredInjectivePlus

namespace Horseshoe

end Horseshoe

end FilteredInjectivePlus

end CochainComplex
