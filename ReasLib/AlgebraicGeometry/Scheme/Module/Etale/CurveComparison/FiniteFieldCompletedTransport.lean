/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ContinuousCompletedRingTransport
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.GeometricCyclotomic
public import ReasLib.FieldTheory.Finite.ProfiniteGalois

/-!
# Completed group ring stages over finite fields

This module reexports the arithmetic Frobenius construction relating the
Galois group of a finite field to the profinite integers. It also exposes the
induced maps at finite stages of completed group rings for continuous group
isomorphisms, together with cyclotomic coefficients for geometric pairings.
-/

@[expose] public section
open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace ActualFiniteFieldTransport
variable (k : Type u) [Field k] [Finite k]

variable (Λ : Type (u + 1)) [CommRing Λ]

variable [HasDerivedCategory (ModuleCat.{u + 1}
    (completedGroupRing Λ (ProfiniteGrp.hatZ.{u} : Type u)))]

end ActualFiniteFieldTransport
