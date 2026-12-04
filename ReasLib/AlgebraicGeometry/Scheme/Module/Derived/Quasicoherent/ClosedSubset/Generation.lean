/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.ClosedSubset.Shift
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.CategoryTheory.Pretriangulated.Generation.Orthogonal

/-!
# Generation tools for quasicoherent complexes with closed support

This module reexports shifts for quasicoherent complexes with closed support
and perfectness for derived modules on ringed spaces. It also reexports the
orthogonality formulation of generation, which tests vanishing of maps from
all shifts of a family of objects.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn

end AlgebraicGeometry.Scheme.DerivedQCoh.SupportedOn
