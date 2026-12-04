/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.RootsModuleSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.LinearHomStalk
public import ReasLib.Algebra.Category.Ring.Sheaf.Units.Map

/-!
# Inputs for evaluating roots of unity at geometric stalks

This module reexports the roots-of-unity coefficient setup, maps on
sheaves of units, and constant module charts on pointed étale
neighborhoods. The charts give maps from the model modules to a
geometric stalk by taking germs of constant sections.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.AssociatedModule
noncomputable section
universe u

namespace ActualRootsStalk
variable {Y : Scheme.{u}} [ConnectedSpace Y] (xbar : GeometricPoint Y) (n : ℕ)
variable [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{u + 1}]

end ActualRootsStalk
