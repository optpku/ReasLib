/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal

/-!
# Prerequisites for the projection formula on schemes

This module re-exports affine morphisms, quasi-coherent module sheaves, and
categorical isomorphism classes. It also provides the tensor product, symmetry,
and internal Hom on scheme modules used to formulate projection formulas.
-/

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
