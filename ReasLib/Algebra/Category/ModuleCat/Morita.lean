/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.RingTheory.PicardGroup

/-!
# Module category tools for Morita theory

This module re-exports change-of-rings functors for extension, restriction, and coextension of
scalars, together with their adjunctions. It also re-exports the symmetric monoidal structure
given by tensor product over a commutative ring and the Picard group of that ring, whose
elements are isomorphism classes of modules invertible under tensor product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped ModuleCat.Algebra

universe u

namespace ModuleCat

end ModuleCat
