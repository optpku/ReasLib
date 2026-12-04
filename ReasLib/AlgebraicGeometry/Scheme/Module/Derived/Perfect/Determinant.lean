/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Determinant
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Core

/-!
# Determinant lines for perfect complexes on schemes

This module gathers the algebraic determinant theory for perfect complexes of
Tor amplitude `[-1, 0]`, derived pullback for perfect and quasi-coherent
objects, and the scheme interfaces for derived global sections and invertible
modules. Invertible modules are the geometric setting for determinant lines.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PerfectDerived

namespace TorNegOneZero

namespace Determinant

variable {X : Scheme.{u}}

end Determinant

end TorNegOneZero

end AlgebraicGeometry.Scheme.PerfectDerived

end
