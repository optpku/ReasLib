/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.Tor
import StacksCheckRecall
public import Mathlib.Data.Complex.Basic

@[expose] public section

open MvPolynomial CategoryTheory CategoryTheory.Limits
open scoped ModuleTor

/- Exercise 111.62.7 (Tor computation)
For `R = ℂ[x,y,z]`, `M = R/(x,z)`, and `N = R/(y,z)`, the nonzero integer
Tor degrees are exactly `0` and `1`. The existential nonnegative degree below
expresses the convention that Tor is extended by zero in negative degrees.
-/

