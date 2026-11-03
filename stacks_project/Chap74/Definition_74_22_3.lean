/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry.AlgebraicSpace

universe u v

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}

/- Definition 74.22.3: descent data for algebraic spaces over algebraic spaces with respect
to a family of morphisms of algebraic spaces over a scheme `S` with fixed target, together
with their compatible componentwise morphisms. -/

variable (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

variable (sq : ∀ i j, ChosenPullback (f i) (f j))
variable (sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

