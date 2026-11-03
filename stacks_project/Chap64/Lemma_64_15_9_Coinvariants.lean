/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RepresentationTheory.Coinvariants

/-!
# Coinvariants of monoid-algebra modules

The quotient and descent API is provided by the shared coinvariants owner.
-/

universe u v w x

open scoped MonoidAlgebra

#check (MonoidAlgebra.Coinvariants :
    ∀ (Λ : Type u) (G : Type v) (P : Type w) [Ring Λ] [Monoid G] [AddCommGroup P]
    [Module (Λ[G]) P] [Module Λ P], Type w)

