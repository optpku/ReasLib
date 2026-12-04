/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal

/-!
# Imports for Tate motives

This module brings together tensor-invertible objects, monoidal Karoubi
envelopes, and the imports for graph correspondences. It also re-exports the
degree identities used for evaluation and coevaluation in Chow-motive duality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace ChowMotive.Tate

end ChowMotive.Tate
