/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Centralizers in tensor products

This module re-exports Mathlib's formulas for the centralizer of either tensor
factor when the other factor is free over the base ring. It also exposes the Lie
bracket given by the associative commutator, results relating flatness and
torsion-freeness, and the principal ideal ring structure on commutative simple rings.
-/

@[expose] public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u v w

namespace Subalgebra

variable {k : Type u} [Field k]
variable {A : Type v} [Ring A] [Algebra k A]
variable {A₂ : Type w} [Ring A₂] [Algebra k A₂]

end Subalgebra
