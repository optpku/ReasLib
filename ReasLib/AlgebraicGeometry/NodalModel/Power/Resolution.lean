/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NodalModel.Power
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.SingularPointSequence

/-!
# Nodal models and blowup preliminaries

This module re-exports the affine models defined by `xy = π^n), with their coordinate
functions and distinguished point ideals. It also exports results on smooth morphisms,
regular schemes, and at-worst-nodal morphisms, along with the blowup, point closure,
and regular locus modules used to study blowups at singular points.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.NodalModel.Power

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (π : R) [Fact (Irreducible π)]

end AlgebraicGeometry.NodalModel.Power
