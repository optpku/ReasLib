/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Comparison

/-!
# Compatibility names for polynomial-presentation cotangent comparisons
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open HomologicalComplex
open AlgebraicTopology
open scoped Simplicial ZeroObject TensorProduct ChangeOfRings

noncomputable section

universe u

namespace CategoryTheory.CommRingCat.Under
namespace CotangentComplex

open CommRingCat.Under.FreeAlgebra

abbrev kernelModule (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} A :=
  Comparison.kernelModule A B E φ

abbrev differentialsModule (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} A :=
  Comparison.differentialsModule A B E φ

theorem up_rel_negOne_zero : ComplexShape.Rel (ComplexShape.up ℤ) (-1) 0 :=
  Comparison.up_rel_negOne_zero

end CotangentComplex
end CategoryTheory.CommRingCat.Under
