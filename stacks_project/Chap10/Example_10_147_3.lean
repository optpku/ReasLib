/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import StacksCheckRecall

@[expose] public section

/-!
# Example 10.147.3

@stack 03GF

The explicit cyclotomic quotient model is retained on the source-facing
statement.  The intermediate root and derivative calculations are proof-only
and are not part of the public API.
-/

noncomputable section

open scoped BigOperators
open Polynomial

section

variable (p d : ℕ)

local notation "K" => Localization.Away (p : ℤ)
local notation "P" => cyclotomic p K
local notation "A" => AdjoinRoot P
local notation "ζ" => (AdjoinRoot.root P : A)

end

@[stacks 03GF "cyclotomic polynomial owner"]
#check @Polynomial.cyclotomic_prime_mul_X_sub_one

@[stacks 03GF "adjoined-root owner"]
#check @AdjoinRoot.root

