/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.Representability
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 44.2.5: for a morphism `X ⟶ S` of affine schemes and `d : ℕ`, the
degree-`d` Hilbert functor `Hilbert.functor X d` is representable. -/

