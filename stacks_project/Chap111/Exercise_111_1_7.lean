/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Kummer.Irreducibility
import StacksCheckRecall

@[expose] public section

open Polynomial

universe u

/- Exercise 111.1.7 (1): the characteristic of a field containing a primitive
positive `n`th root of unity does not divide `n`. -/

/- Exercise 111.1.7 (2): if `a` is not a `d`th power for any divisor `d` of `n`
with `1 < d`, the quotient adjoining a root of `X ^ n - C a` is a field. -/

