/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalCohomology.PrincipalQuotient
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.Depth
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent

/-!
# Local cohomology and Serre conditions

This module re-exports the local cohomology infrastructure and the stalkwise
depth bounds defining Serre's conditions for locally Noetherian schemes. It
also collects the affine setup for closed subschemes cut out by nested ideals
and the reduced closed subschemes attached to irreducible components.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open scoped ENat

noncomputable section

universe u

namespace Module.LocalCohomology

end Module.LocalCohomology

end
