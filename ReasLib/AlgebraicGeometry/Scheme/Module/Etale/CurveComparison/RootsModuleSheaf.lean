/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LinearSheafHom
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NormalizedKummerTrace
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Ring.ULift

/-!
# Coefficient ring for the étale sheaf of roots of unity

`ActualRootsModule.Coeff` is a universe lift of `ZMod n`, the ring of
integers modulo `n`. It places the coefficient ring in the universe used
for modules on the small étale site in the roots of unity construction.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace ActualRootsModule
variable (Y : Scheme.{u}) (n : ℕ)
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]

/-- A universe copy of Z/n for the published finite-coefficient API. -/
abbrev Coeff := ULift.{u + 1} (ZMod n)

end ActualRootsModule
