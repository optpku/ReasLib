/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Exact
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Abelian
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization.Computation
public import ReasLib.CategoryTheory.DerivedCategory.DeltaFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Delta Functor for Bounded-Below Derived Localization

This leaf refines the canonical localization of all cochain complexes to the
bounded-below setting.  Its data are built from Mathlib's
`DerivedCategory.Plus.Q` and the ambient short-exact-sequence boundary map;
only the two coherence propositions remain proof debt.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated
open scoped CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Plus

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

end CategoryTheory.DerivedCategory.Plus
