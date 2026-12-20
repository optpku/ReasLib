/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.Finite.Extension
public import ReasLib.Topology.Algebra.Category.ProfiniteGrp.DegreeExtension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.ResidualGaloisModule
public import ReasLib.FieldTheory.Finite.ArithmeticFrobenius

/-!
# Finite-field degree maps

Finite extension test covers determine the geometric-Frobenius-normalized
continuous degree map and its arithmetic fundamental-group extension.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.SchemeOverField
open scoped Topology
noncomputable section
universe u

namespace ProfiniteGrp.DegreeExtension

/-- A finite quotient coordinate of the degree map. -/
abbrev SpecDegreeQuotient (H : FiniteIndexNormalSubgroup integerGroup.{u + 1}) :=
  integerGroup.{u + 1} ⧸ H.toSubgroup

/-- The testing field has the degree of the actual finite quotient. -/
noncomputable abbrev specDegreeField (k : Type u) [Field k] [Fintype k]
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (H : FiniteIndexNormalSubgroup integerGroup.{u + 1}) : Type u :=
  ULift.{u} (FiniteField.Extension k p H.toSubgroup.index)

end ProfiniteGrp.DegreeExtension
