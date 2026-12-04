/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Field predicates and finite-dimensional vector spaces

This module re-exports the `IsField` predicate and the basic theory of
finite-dimensional vector spaces. The latter includes finite-dimensionality of
subspaces and quotients and the equivalence of injectivity and surjectivity for
endomorphisms of finite-dimensional spaces.
-/

@[expose] public section

universe u v

