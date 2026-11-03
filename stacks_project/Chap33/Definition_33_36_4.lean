/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Relative

@[expose] public section

/-!
# Definition 33.36.4 compatibility entry point

The reusable relative-Frobenius target, map, and projection computations are
owned by `ReasLib.AlgebraicGeometry.Scheme.Frobenius.Relative`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

variable {p : ℕ} [Fact p.Prime]
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Scheme.IsCharP S p]

/- Definition 33.36.4: the relative Frobenius is the morphism over `S` from `X` to the
pullback of `f` along the absolute Frobenius of `S`. -/

