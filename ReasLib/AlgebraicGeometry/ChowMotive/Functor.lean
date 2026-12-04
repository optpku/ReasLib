/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.Correspondence.Graded.GraphFunctor
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear

/-!
# Imports for functors to Chow motives

This module brings together the degree-zero graph and graded correspondence
imports with the Karoubi-envelope model of Chow motives. It also re-exports
the categorical imports for linearity and idempotent completion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents

noncomputable section

universe u

namespace ChowMotive

open AlgebraicGeometry
open AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

end ChowMotive
