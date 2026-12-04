/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Cohomology products for derived modules on ringed spaces

This module re-exports the constructions for cohomology pairings of cochain complexes,
together with cohomology, derived tensor products, and the tensor unit for modules
on a ringed space. A cochain pairing induces a product in cohomology when its pairing
on cocycles descends to cohomology classes. The exports also include fully faithful
functors into the derived category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open RingedSpace
open DerivedCategory MonoidalClosed ModuleDerived
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

end AlgebraicGeometry.RingedSpace.ModuleDerived
