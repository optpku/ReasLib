/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.Flat
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.KrullDimension.FiniteType.Local
public import ReasLib.RingTheory.KrullDimension.GoingDown
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Local dimension after a field extension

@stack 00P4
@stack 0CWE

This leaf records invariance of local topological dimension at corresponding
points after extending the ground field of a finite-type algebra, together
with the corresponding fiber-local dimension formulas.
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w

namespace Algebra.FiniteType

end Algebra.FiniteType
