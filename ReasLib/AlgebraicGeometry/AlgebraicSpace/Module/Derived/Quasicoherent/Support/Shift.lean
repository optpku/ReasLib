/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.Support
public import Mathlib.CategoryTheory.ObjectProperty.Shift

/-!
# Shifts and support for derived quasi-coherent modules

This module re-exports the full subcategory of complexes with quasi-coherent
cohomology supported on a subset of an algebraic space. It also re-exports
Mathlib's framework for expressing closure of an object property under shifts.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SupportedOn

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh.SupportedOn
