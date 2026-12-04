/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization.NeighborhoodComparison
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Open
public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Regular.Defs

/-!
# Imports for local cohomology and finite étale neighborhoods

This module re-exports open neighborhoods of a closed subscheme and diagrams of
module sections over such neighborhoods in an affine algebraization setup.
The imports also supply Noetherianity of open subschemes, local cohomology,
adic completion, and regular sequences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.finiteEtaleNeighborhoodRestriction

end AlgebraicGeometry.Scheme.finiteEtaleNeighborhoodRestriction
