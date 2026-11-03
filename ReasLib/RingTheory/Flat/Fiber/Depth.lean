/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Finite
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.RingHom.Fiber.Quotient

/-!
# Depth Along Flat Local Maps

@stack 0337
@stack 0338

The depth formulas in this leaf are stated on the canonical closed fiber
`(maximalIdeal R).Fiber S`.  They are independent of the Chapter 10 proof
presentation and form the common base for Cohen--Macaulay and Serre-condition
permanence results.
-/

@[expose] public section

open IsLocalRing
open scoped TensorProduct Algebra.TensorProduct.Right

namespace Algebra.Fiber

universe u v w x

end Algebra.Fiber
