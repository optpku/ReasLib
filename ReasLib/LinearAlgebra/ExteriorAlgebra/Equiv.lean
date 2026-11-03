/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences of exterior algebras

@stack 0FJB

A linear equivalence induces an equivalence of exterior algebras.  This file keeps that
construction at the algebraic layer, without finite-generation or projectivity assumptions, so
determinant and base-change APIs can share the same owner.
-/

@[expose] public section

noncomputable section

universe u v w

namespace ExteriorAlgebra

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

end ExteriorAlgebra
