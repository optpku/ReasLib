/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Colimit.Point
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections to derived colimits

This leaf owns the canonical comparison from evaluation of an `A`-valued presheaf at an object
`U` to its derived colimit over `C`. The coefficient-general construction is the reusable owner;
abelian-group and module-valued names are thin source-facing specializations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite
open scoped CategoryTheory

noncomputable section

universe q q' u v w

namespace CategoryTheory.DerivedColimit

variable {C : Type u} [Category.{v} C]

end CategoryTheory.DerivedColimit
