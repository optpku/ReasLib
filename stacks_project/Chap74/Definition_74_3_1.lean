/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Quasicoherent.DescentData
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

variable {I : Type v} {S : Scheme.{u}} {X : AlgebraicSpace S}
  (Xᵢ : I → AlgebraicSpace S) (f : ∀ i, Xᵢ i ⟶ X)

/- Definition 74.3.1: descent data for quasi-coherent sheaves with respect to a family of
morphisms of algebraic spaces over a scheme `S` with fixed target, together with their
compatible componentwise morphisms. -/

