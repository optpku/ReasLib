/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommFiniteCoefficient

/-!
# Finite coefficient imports for intrinsic duality

This module re-exports the finite coefficient interface used for intrinsic
duality on the small étale site. It provides positivity of the cardinality
of a finite coefficient ring, including the zero ring.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace NoncommIntrinsicDual
variable (R : Type (u + 1)) [Ring R] [Finite R]
variable (Y : Scheme.{u})

variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]
variable (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R))

end NoncommIntrinsicDual
