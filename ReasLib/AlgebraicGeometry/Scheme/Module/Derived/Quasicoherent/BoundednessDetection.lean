/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Truncation
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Generation

/-!
# Boundedness tools for quasicoherent derived categories

This module reexports derived global sections, truncation tools for perfect
complexes, and generation tools for derived modules with quasicoherent
cohomology. It also imports the list-based formulation of equivalence among
several conditions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory.TStructure
open RingedSpace.ModuleDerived RingedSpace.Module.Derived
open scoped CartesianClosed DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
variable (G E : Scheme.ModuleDerived.Quasicoherent X)

variable (hG_generator : IsWeakGenerator G)

section Monoidal

end Monoidal

section Monoidal

end Monoidal

section Tensor

end Tensor

section Monoidal

end Monoidal

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

variable (G E : Scheme.ModuleDerived.Quasicoherent X)

variable (hG_generator : IsWeakGenerator G)

end AlgebraicGeometry.Scheme.DerivedQCoh

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

end AlgebraicGeometry.Scheme.DerivedQCoh
