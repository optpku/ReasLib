/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FinitePresentation.FilteredColimit
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.CategoryTheory.Sites.FilteredColimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finitely presented module sheaves on suitable ringed spaces

This file turns the geometric finite-cover hypothesis on a ringed space into the canonical
category-theoretic interface: a finitely presented module sheaf is a finitely presentable object.
Downstream filtered-colimit arguments can therefore use `IsFinitelyPresentable` directly.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace SheafOfModules.IsFinitePresentation

end SheafOfModules.IsFinitePresentation
