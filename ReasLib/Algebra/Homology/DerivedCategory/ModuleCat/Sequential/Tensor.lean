/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sequential.Monoidal
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.Evaluation
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential.Resolution
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Braiding
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor products of sequential varying-ring modules

@stack 091H

Stagewise K-flat representatives supply the canonical unbounded derived tensor product on a
sequential varying-ring module category.  The generic `DerivedTensor` API owns the tensor object,
its symmetry, and exactness in each variable; this leaf installs only the varying-ring existence
and evaluation-compatibility facts.
-/

@[expose] public section

open CategoryTheory ComplexShape Opposite

noncomputable section

universe u

namespace CategoryTheory.SequentialInverseSystem.ModuleSystem

-- Local instance justification (defeq pin): the K-flat existence statements use the standard
-- derived-category localizations on the varying-ring module category and on every stage.
attribute [local instance] HasDerivedCategory.standard

end CategoryTheory.SequentialInverseSystem.ModuleSystem
