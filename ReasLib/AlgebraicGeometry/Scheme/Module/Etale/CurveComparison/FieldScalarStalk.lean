/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldModuleDescent
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.DiscreteScalarRestriction

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u

namespace FieldScalarStalk
variable (k : Type u) [Field k]
variable {S T : Type (u + 1)} [Ring S] [Ring T] (h : S →+* T)
variable [(Spec (CommRingCat.of k)).smallEtaleTopology.HasSheafCompose (ModuleCat.restrictScalars.{u + 1} h)]

end FieldScalarStalk
