/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import ReasLib.CategoryTheory.Filtration.Complex.StageTower
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Filtered realizations of derived inverse systems

A filtered complex determines an inverse system in the derived category through its
filtration stages, together with a canonical cocone to its underlying complex. This file
packages that construction, its functoriality, and a concrete realization bundle.
-/

open CategoryTheory.Limits Opposite

noncomputable section

universe t w v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]

namespace Realization

end Realization

end CategoryTheory.FilteredComplex
