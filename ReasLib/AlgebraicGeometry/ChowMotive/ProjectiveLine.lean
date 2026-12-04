/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Linear
public import ReasLib.AlgebraicGeometry.Correspondence.ProjectiveLine
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.Transpose.Graph
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowMotive.Tate
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal
public import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# Imports for the Chow motive of the projective line

This module re-exports the standard projective line, correspondences on its
self-product, and graph and transposed-graph constructions. It brings these
together with graded correspondences, the duality and Tate imports, and
Karoubi-envelope constructions for linearity, tensor products, and biproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace ChowMotive.ProjectiveLine

variable {k : Type u} [Field k]

end ChowMotive.ProjectiveLine
