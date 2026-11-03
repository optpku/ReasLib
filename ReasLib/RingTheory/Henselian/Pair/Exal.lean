/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Smooth.Locus
public import ReasLib.RingTheory.Extension.SquareZero
public import ReasLib.RingTheory.Henselian.Pair.BaseChange

/-!
# Henselization of square-zero algebra extensions

Pair henselization of geometric square-zero extensions induces a map on
cotangent extension classes. For finite coefficients over a finite type
algebra over a field, smooth away from the distinguished closed subset,
this map is bijective.
-/

public section
noncomputable section
universe u

open Algebra Algebra.Generators Algebra.Extension CategoryTheory RingPairCat
open scoped TensorProduct

namespace Algebra.Exal

variable (B N : Type u) [CommRing B] [AddCommGroup N] [Module B N]

end Algebra.Exal

namespace Algebra.SquareZeroAlgExtension

variable {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

end Algebra.SquareZeroAlgExtension

namespace Algebra.Exal

variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

end Algebra.Exal
