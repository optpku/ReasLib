/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Ring
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Pullback

/-!
# Pullback of perfect complexes and K-theory

This module re-exports the tensor product and Grothendieck group machinery for
perfect complexes, together with derived pullback of perfect complexes on
ringed spaces. Derived pullback preserves perfectness, as needed to pull back
their classes in K-theory.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0

variable {X Y Z : Scheme.{u}}

end AlgebraicGeometry.Scheme.K0
