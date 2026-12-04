/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowMotive.Representability

/-!
# Imports for Manin's identity principle

This module re-exports the Chow motive degree formulas for duality and
representability. These identify the graded degrees of diagonal evaluation
and coevaluation classes and express the Chow degree as the difference of
Tate indices.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Correspondence
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace ChowMotive

end ChowMotive
