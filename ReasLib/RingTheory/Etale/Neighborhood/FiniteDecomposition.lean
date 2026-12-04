/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Prod
public import ReasLib.RingTheory.KrullDimension.Fiber.MinimalPrime

/-!
# Étale algebras, products, and fiber components

This module re-exports the category of commutative algebras, basic étale algebra
theory, and the constructions of tensor products and products of algebras. It
also exposes the condition that every irreducible component of a residue-field
fiber has positive Krull dimension.
-/

@[expose] public section

universe u v

open scoped TensorProduct

namespace Algebra

end Algebra
