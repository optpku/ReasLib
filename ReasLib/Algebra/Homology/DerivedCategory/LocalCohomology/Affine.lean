/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Cech
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Support

/-!
# Local cohomology and support on affine schemes

This module reexports the extended Čech complex framework for local cohomology and the
support API for derived quasi-coherent modules on affine schemes. The support API includes
the closed subset of `Spec A` consisting of the prime ideals containing a given ideal of `A`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

open AlgebraicGeometry

end CategoryTheory.DerivedCategory.LocalCohomology
