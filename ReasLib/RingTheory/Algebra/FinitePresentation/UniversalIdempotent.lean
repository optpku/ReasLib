/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Idempotents, finite presentation, and tensor product maps

This module re-exports the theory of elements satisfying `e * e = e` and
of algebras presented by finitely many generators and relations. It also
re-exports maps between tensor products of algebras, including their universal
property and the symmetry and associativity isomorphisms.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.FinitePresentation

end Algebra.FinitePresentation
