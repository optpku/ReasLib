/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.SquareZero.Shift
import StacksCheckRecall

/-!
# A nonsplit universally injective map of free modules

Example 15.15.5 is recalled from the explicit square-zero shift owner. The owner also exposes the
cokernel and each property in the source's side remark.

@stack 05GR
-/

@[expose] public section

@[stacks 05GR "Example 15.15.5, coefficient ring"]
#check @MvPolynomial.SquareZero.Shift.Ring

@[stacks 05GR "Example 15.15.5, shift map"]
#check @MvPolynomial.SquareZero.Shift.map

@[stacks 05GR "Example 15.15.5, cokernel"]
#check @MvPolynomial.SquareZero.Shift.Cokernel

