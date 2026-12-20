/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Algebra.TensorProduct.Multiplication
public import ReasLib.RingTheory.RingHom.Perfect.Basic

/-!
# Perfect tensor-square multiplication

This is the intrinsic, presentation-theoretic form of perfectness for the
diagonal map.  Unlike a chosen derived-module model, it is universe-polymorphic.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace RingHom

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]

/-- The map-first perfect-diagonal condition used in Lemmas 23.10.1 (0FCW) and 23.10.2
(0FCX). -/
@[algebraize RingHom.DiagonalIsPerfect.toAlgebra,
  stacks 0FCW "perfect diagonal of a ring map",
  stacks 0FCX "perfect diagonal of a ring map"]
def DiagonalIsPerfect (f : A →+* B) : Prop :=
  (@Algebra.tensorSquareMultiplication A B _ _ f.toAlgebra).IsPerfectRingMap

/-- Finite Tor dimension of tensor-square multiplication, stated intrinsically for a ring map. -/
@[algebraize RingHom.DiagonalHasFiniteTorDimension.toAlgebra,
  stacks 0FCW "finite Tor dimension of the diagonal",
  stacks 0FCX "finite Tor dimension of the diagonal"]
def DiagonalHasFiniteTorDimension (f : A →+* B) : Prop :=
  (@Algebra.tensorSquareMultiplication A B _ _ f.toAlgebra).HasFiniteTorDimension

namespace DiagonalIsPerfect

end DiagonalIsPerfect

namespace DiagonalHasFiniteTorDimension

end DiagonalHasFiniteTorDimension

end RingHom
