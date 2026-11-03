/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ProjectiveAmplitude
public import ReasLib.CategoryTheory.Pretriangulated.Triangle.Split
import Mathlib.Tactic.CrossRefAttribute

/-!
# Splitting from projective amplitude

@stack 0BCG

Projective amplitude gives the expected vanishing against an upper-truncated target.  Applied to
the connecting morphism of a distinguished triangle, this yields a compatible biproduct
splitting; one more degree of vanishing makes that splitting unique.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

universe u

namespace CategoryTheory

variable {R : Type u} [Ring R]

local notation "DMod" => DerivedCategory (ModuleCat R)
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat R)

end CategoryTheory
