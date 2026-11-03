/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent.Support
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.Regular

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry.SchemeOverField

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

open DerivedCategory.DerivedTensor RingedSpace RingedSpace.ModuleDerived

end AlgebraicGeometry.Scheme
