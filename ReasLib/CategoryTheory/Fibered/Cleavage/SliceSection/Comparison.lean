/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing cartesian slice functors with cleavage sections

Every cartesian functor from `C/U` to a category over `C` is canonically isomorphic to the
slice section obtained by reindexing its value at `𝟙 U`.  This file owns that comparison at the
universe-polymorphic `CartesianBasedFunctor` layer, independently of bundled fibred categories
and of any property-selected quasi-inverse to evaluation.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

open Functor

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

namespace Functor.Cleavage.SliceSection.Comparison

end Functor.Cleavage.SliceSection.Comparison

end CategoryTheory
