/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange

/-!
# Composition of relative linear duals

For a tower of commutative algebras `A → B → C`,
`Algebra.RelativeDual.comp` sends a `B`-linear functional `C →ₗ[B] B`
and an `A`-linear functional `B →ₗ[A] A` to their composite in
`Module.Dual A C`. The construction restricts scalars on the first
functional to `A` before composing.
-/

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.RelativeDual TensorProduct TensorProduct.Right

universe u v w z

/-- Composition of relative linear duals along a tower `A → B → C`. -/
def Algebra.RelativeDual.comp
    (A : Type u) (B : Type v) (C : Type w)
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (g : Module.Dual B C) (f : Module.Dual A B) :
    Module.Dual A C :=
  f.comp (g.restrictScalars A)

