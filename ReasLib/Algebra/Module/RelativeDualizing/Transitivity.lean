/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import ReasLib.Algebra.Module.RelativeDualizing.BaseChange

@[expose] public section

open AlgebraicGeometry
open scoped Algebra.DualModule Algebra.RelativeDual TensorProduct TensorProduct.Right

universe u v w z

/-- Composition of relative linear duals along a tower `A → B → C`. -/
def Algebra.RelativeDual.comp
    (A : Type u) (B : Type v) (C : Type w)
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (g : Module.Dual B C) (f : Module.Dual A B) :
    Module.Dual A C :=
  f.comp (g.restrictScalars A)

