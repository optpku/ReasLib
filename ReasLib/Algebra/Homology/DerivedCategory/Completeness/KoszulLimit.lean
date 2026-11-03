/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedAction
public import ReasLib.Algebra.Homology.Koszul.PowerTower
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion from powered Koszul limits

For a finite family `f : Fin r → A` and `K : D(A)`, this file owns the powered-Koszul
derived tensor tower, its canonical maps from `K`, and the data-bearing comparison with a chosen
derived limit.  The comparison is the canonical `IsDerivedLimit.Comparison`, so its derived-limit
presentation and all stage equations remain explicit data.

@stack 091Z
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite

universe u

namespace CategoryTheory.DerivedCategory.KoszulLimit

variable {A : Type u} [CommRing A] {r : ℕ}

local notation "DMod" => DerivedCategory (ModuleCat A)

namespace Comparison

end Comparison

end CategoryTheory.DerivedCategory.KoszulLimit
