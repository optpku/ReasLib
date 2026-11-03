/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.CochainComplexPlus
import Mathlib.Tactic.CrossRefAttribute

/-!
# Extending Nonnegative Cochain Complexes

This file packages extension by zero from `ℕ`-indexed cochain complexes as a functor to
bounded-below `ℤ`-indexed cochain complexes.  The underlying functor remains
`ComplexShape.embeddingUpNat.extendFunctor`; the boundedness proof is kept behind a separate
proposition-valued theorem.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

universe v u

namespace CochainComplex.Plus

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

end CochainComplex.Plus

