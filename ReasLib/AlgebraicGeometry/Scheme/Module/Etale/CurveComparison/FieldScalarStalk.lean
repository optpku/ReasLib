/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.FieldModuleDescent
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.DiscreteScalarRestriction

/-!
# Scalar restriction and field stalks

This module re-exports étale descent over a field and restriction of scalars
for modules and discrete representations. The setting is a change of
coefficient rings for which composing with restriction of scalars sends
sheaves on the small étale site of the field to sheaves.
-/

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
