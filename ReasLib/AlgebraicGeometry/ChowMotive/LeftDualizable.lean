/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.CategoryTheory.Monoidal.Duality.Dualizable
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal

/-!
# Imports for left duality of Chow motives

This module brings together Chow motives, the grading identities for
correspondences, and monoidal dualizability. It also re-exports the monoidal
structure on Karoubi envelopes, where the tensor product of two objects carries
the tensor product of their idempotents.
-/

@[expose] public section

universe u

namespace ChowMotive

end ChowMotive
