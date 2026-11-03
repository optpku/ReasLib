/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Polynomial
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

@[expose] public section

/-!
# Spectral Images of Tensor Subalgebras

@stack 037F

Localizing a tensor product at an element from a tensor subalgebra does not change its image on
the spectrum of the right tensor factor.
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w

namespace Algebra.TensorProduct

end Algebra.TensorProduct
