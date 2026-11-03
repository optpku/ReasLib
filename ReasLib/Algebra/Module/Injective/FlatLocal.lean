/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Injective
public import ReasLib.Algebra.Module.Injective.Hull
public import ReasLib.Algebra.Module.Injective.MaximalIdeal
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.RingHom.Local.MaximalIdeal

@[expose] public section

open IsLocalRing
open scoped TensorProduct TensorProduct.Right

universe u v w

namespace LinearMap.IsInjectiveHull

end LinearMap.IsInjectiveHull
