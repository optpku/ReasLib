/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.Topology.LocallyConstant.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ResidueField.MinimalFreeModel
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk

/-!
# Euler characteristics of derived fibers

This module collects the interfaces for Euler characteristics, residue fields,
locally free models of perfect complexes, stalkwise Tor dimension, and locally
constant functions. The fiber Euler characteristic at a point is the
alternating sum of the dimensions of the cohomology of the complex after
derived pullback to the residue field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived
