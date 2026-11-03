/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.Ramification
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Curve
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

universe u

/- Lemma 53.12.4 local ramification definitions and computation bridges. -/
@[stacks 0C1F] #check
  (AlgebraicGeometry.Scheme.Hom.ramificationIndexAt :
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X), ℕ)

