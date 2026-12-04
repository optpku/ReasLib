/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Basic
public import ReasLib.AlgebraicGeometry.ChowCohomology.Completion

/-!
# Degree cutoffs for localized Chern classes

This module re-exports homogeneous bivariant classes with a degree cutoff,
which use ambient classes below the cutoff and relative classes at and above it.
It also gathers the Chow cohomology completion interface and its open restriction
setting for working degree by degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open BivariantClass BivariantClass.Cutoff

end AlgebraicGeometry.LocalizedChern
