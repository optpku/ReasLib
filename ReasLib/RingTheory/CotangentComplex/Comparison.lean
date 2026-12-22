/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# Kernel-to-differentials comparison of a polynomial presentation

The two-term `A`-module complex `J ⟶ Ω_{P/A} ⊗_P B` of a polynomial
presentation `φ : A[E] ⟶ B`, the canonical map `P ⟶ P_0` to the standard degree-zero
term, and the evaluation of `𝒥 ⟶ Ω` into the standard-resolution mapping cone that
computes `Lπ_!(𝒥 ⟶ Ω)` in `D(A)`.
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
namespace CotangentComplex.Comparison

open CommRingCat.Under.FreeAlgebra

/-- The kernel of a polynomial presentation `φ : A[E] ⟶ B`, viewed as an `A`-module. -/
def kernelModule (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars ((functor A).obj E).hom.hom).obj
    (ModuleCat.of ((functor A).obj E).right (RingHom.ker φ.right.hom))

/-- The module `Ω_{P/A} ⊗_P B` of a polynomial presentation, viewed as an `A`-module. -/
def differentialsModule (A : CommRingCat.{u}) (B : Under A) (E : Type u)
    (φ : (functor A).obj E ⟶ B) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars B.hom.hom).obj
    ((ModuleCat.extendScalars φ.right.hom).obj
      (CommRingCat.KaehlerDifferential ((functor A).obj E).hom))

/-- The relation `ComplexShape.up ℤ` used to include the degree-zero kernel into the mapping
cone in cohomological degree `-1`. -/
theorem up_rel_negOne_zero : ComplexShape.Rel (ComplexShape.up ℤ) (-1) 0 := rfl

end CotangentComplex.Comparison
end CategoryTheory.CommRingCat.Under
