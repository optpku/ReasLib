/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.ConstantRank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.TensorInvertible
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.TensorInvertible

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.ChernClass.Derived
open scoped BigOperators DirectSum CategoryTheory.DerivedCategory.DerivedTensor

universe u

/- Lemma 42.46.10: If a perfect derived module has constant integer virtual rank, tensoring
by an invertible module changes every Chern class by the generalized binomial formula. -/

