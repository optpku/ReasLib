/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor

/-!
# Tensor instances for derived scheme modules

This module re-exports the tensor product in the derived category of scheme modules
with the right factor fixed and the K-flat localization model for derived tensor on a
ringed space. It also exposes the tensor product, symmetry, and internal Hom on sheaves
of modules before deriving.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.DerivedCategory
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula

end AlgebraicGeometry.Scheme.ModuleDerived.ProjectionFormula
