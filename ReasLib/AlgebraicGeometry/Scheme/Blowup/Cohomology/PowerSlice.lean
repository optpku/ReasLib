/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ExtAnnihilation
public import ReasLib.Algebra.Module.IdealPower.Slice.Quotient
public import ReasLib.Algebra.Module.ProjectiveFactorIdeal
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.AssociatedGraded

@[expose] public section

/-!
# Ideal-power slices in blowup cohomology

This module re-exports the quotients `I ^ q / I ^ (q + m)` as modules over
`A ⧸ I ^ m` and the transition maps between diagonal slices. It brings these
together with associated graded methods for blowups and the relation between
ideal annihilation of `Ext¹` and scalar factorization for two-term complexes,
alongside the theory of projective-factor ideals.
-/

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u v

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
