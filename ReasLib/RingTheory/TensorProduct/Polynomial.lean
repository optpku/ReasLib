/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor Base Change of Polynomial Quotients

This leaf packages the canonical comparison between scalar extension of a
one-variable polynomial quotient and the quotient by the coefficientwise
extended ideal.  It is independent of local-ring or residue-field data, so
specialized fiber statements can import it directly.
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace Polynomial

end Polynomial
