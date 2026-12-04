/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.AdicSections
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Cohomology.AssociatedGraded
public import ReasLib.Algebra.Module.ProjectiveFactorIdeal

@[expose] public section

/-!
# Adic and graded tools for blowup cohomology

This module re-exports the transition maps on tensor products of ideal powers
with quotient-ring modules, along with the associated graded constructions
for blowups. It also supplies projective-factor ideals, which record the
scalars whose action on a module factors through a projective module.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
noncomputable section
universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
