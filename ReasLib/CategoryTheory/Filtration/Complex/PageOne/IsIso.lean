/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.PageOne

/-!
# Isomorphism transport for the boundary-model first page

The page-one map and its bidegree components inherit isomorphism status from an isomorphism of
filtered complexes.  Keeping these instances in a small leaf makes spectral-sequence transport
available without importing additive or convergence layers.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Page.One

variable {C : Type u} [Category.{v} C] [Abelian C]

variable {K L : FilteredComplex C} (f : K ⟶ L) [IsIso f]

end CategoryTheory.FilteredComplex.Page.One
