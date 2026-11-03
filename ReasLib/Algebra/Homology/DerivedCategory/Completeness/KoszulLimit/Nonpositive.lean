/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness.KoszulLimit
public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.CrossRefAttribute

/-!
# Nonpositive derived-complete objects and powered Koszul complexes

For an object derived complete with respect to a finitely generated ideal, this file compares
nonpositive cohomological bounds before and after tensoring with the quotient and with the first
stage of the powered Koszul tower.

@stack 0H83
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped DerivedTensorProduct KoszulComplex

universe u

namespace CategoryTheory.DerivedCategory.KoszulLimit

variable {A : Type u} [CommRing A] {r : ℕ}

end CategoryTheory.DerivedCategory.KoszulLimit
