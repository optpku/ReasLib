/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition
public import ReasLib.AlgebraicGeometry.ChowCohomology.FirstChern
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction
public import Mathlib.Algebra.Group.Center

/-!
# First Chern classes and bivariant composition

This module brings together the operational first Chern class, restriction
in Chow cohomology, and composition of bivariant operations. It also
re-exports the ring center used to formulate commutation with other classes.
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChowCohomology

end AlgebraicGeometry.ChowCohomology
