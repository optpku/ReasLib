/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Derived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local complex models of derived modules

This file owns the source-independent pattern in which the restriction of a derived module to an
open subspace is represented by a complex satisfying an `ObjectProperty`.  Specializations such
as strictly perfect, bounded finite locally free, and bounded flat models belong in downstream
leaves.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.LocalModel

variable {X : RingedSpace.{u}}

/-- Complexes of modules on the open subspace `U` of `X`. -/
abbrev ComplexOn (X : RingedSpace.{u}) (U : Opens X.carrier) :=
  _root_.CochainComplex (Modules (X.restrict U.isOpenEmbedding)) ℤ

end AlgebraicGeometry.RingedSpace.ModuleDerived.LocalModel
