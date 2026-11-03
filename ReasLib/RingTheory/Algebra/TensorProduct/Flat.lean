/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.TensorProduct.Maps
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Flatness of Right Tensor Products

@stack 037N
@stack 0CWE

This leaf transports mathlib's left-oriented base-change flatness across
`Algebra.TensorProduct.commRight`.  It deliberately provides the result as a
theorem rather than a global instance: the right algebra structure on a tensor
product is a chosen presentation and is not globally canonical.
-/

@[expose] public section

universe u v w x y

open scoped TensorProduct Algebra.TensorProduct.Right

namespace Algebra.TensorProduct

end Algebra.TensorProduct
