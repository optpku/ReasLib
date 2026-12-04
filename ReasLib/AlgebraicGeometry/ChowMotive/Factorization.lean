/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Retract
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal
public import ReasLib.AlgebraicGeometry.Correspondence.Category.Linear
public import ReasLib.AlgebraicGeometry.Correspondence.Monoidal
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear
public import ReasLib.AlgebraicGeometry.Correspondence.ProjectiveLine.Object
public import ReasLib.AlgebraicGeometry.ChowMotive

/-!
# Imports for factorization through Chow motives

This module re-exports Chow motives and the ordinary and graded correspondence
imports, including those for the projective line. Its categorical imports cover
linear functors, retracts, tensor-invertible objects, and linear and monoidal
structures on Karoubi envelopes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe w v u

namespace ChowMotive

open AlgebraicGeometry AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

namespace Factorization

variable {C : Type v} [Category.{w} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [SymmetricCategory C]

end Factorization

end ChowMotive

namespace ChowMotive.ProjectiveLine

open AlgebraicGeometry AlgebraicGeometry.Correspondence CategoryTheory
open CategoryTheory.Idempotents
open scoped CategoryTheory.MonoidalCategory

end ChowMotive.ProjectiveLine
