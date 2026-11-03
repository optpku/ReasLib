/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kahler differentials of symmetric algebras

@stack 07EV

This file records the conormal sequence associated to a finite-free presentation of the module of
generators of a symmetric algebra.
-/

@[expose] public section

open scoped TensorProduct
open Algebra

universe u v

namespace SymmetricAlgebra

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommMonoid M] [Module A M]
variable {m : ℕ}

end SymmetricAlgebra
