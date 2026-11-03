/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Length
import StacksCheckRecall

@[expose] public section

universe u v

/- Exercise 111.9.2: a module `M` over a ring `R` has `Module.length R M = 1`
if and only if it is isomorphic to `R ⧸ m` for some maximal ideal `m` of `R`. -/

