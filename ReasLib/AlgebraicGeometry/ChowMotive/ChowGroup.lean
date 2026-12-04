/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear
public import Mathlib.Algebra.Category.ModuleCat.Images

/-!
# Imports for Chow groups of motives

This module re-exports the Karoubi-envelope model of Chow motives and the
imports for linear graded correspondences and linear Karoubi envelopes. It also
exports images in the category of modules, where an idempotent acting on a Chow
group can be represented by its image.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence

noncomputable section

universe u

namespace ChowMotive

variable {k : Type u} [Field k]

end ChowMotive
