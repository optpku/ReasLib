/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation
public import ReasLib.CategoryTheory.Pretriangulated.Functor.RLinearEquivalence

/-!
# Ingredients for derived Morita theory

This module reexports the derived category of modules over a differential graded
algebra, generation tools for complexes with quasicoherent cohomology, and linear
triangulated equivalences.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

end AlgebraicGeometry.Scheme.DerivedQCoh
