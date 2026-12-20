/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.Topology.Catenary
public import ReasLib.Topology.KrullDimension.Equidimensional
public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.Topology.Specialization.Dimension

/-!
# Dimension of locally algebraic schemes over a field

This module relates topological and local-ring dimensions to residue-field
transcendence degrees for schemes locally of finite type over a field.
-/

@[expose] public section

open Specialization TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

/-- The transcendence degree over the base field of the residue field at a point. -/
noncomputable abbrev baseFieldTrdegAt (X : SchemeOverField k) (x : X.left) : ℕ :=
  Cardinal.toNat (Algebra.trdeg k (X.left.residueField x))

end AlgebraicGeometry.SchemeOverField
