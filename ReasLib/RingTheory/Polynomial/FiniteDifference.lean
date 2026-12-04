/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Finite differences of polynomials

This module re-exports forward differences and the Gregory–Newton formula,
which expresses shifted function values in terms of iterated differences.
The polynomial results identify the top difference with the leading
coefficient times a factorial and show that differences of order higher
than the degree vanish.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace Polynomial

end Polynomial
