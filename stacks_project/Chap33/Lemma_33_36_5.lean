/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Naturality
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 33.36.5 source bridge

The naturality square for relative Frobenius is checked directly against its
shared mathematical owner.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

variable {p : ℕ} [Fact p.Prime]
variable {X Y S : Scheme.{u}} (x : X ⟶ S) (y : Y ⟶ S) (f : X ⟶ Y)
variable [Scheme.IsCharP S p] (h_over : f ≫ y = x)

/- Lemma 33.36.5: relative Frobenius is natural for morphisms of schemes over a
characteristic-`p` base. -/

