/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.TensorPower
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Euler
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian
public import ReasLib.RingTheory.Polynomial.IntegerValued

/-!
# Hilbert-polynomial family of an invertible sheaf

The derived family `n ↦ L^{⊗ n}` on `ULift ℤ`, and the numerical locus
`Coh^{P,L}_{X/B}` of coherent families with prescribed integral-twist invariants.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory CategoryTheory.ObjectProperty
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The index type `ℤ` at the universe of numerical invariants of `CohStack`. -/
abbrev hilbertIndex : Type u :=
  ULift.{u, 0} ℤ

end AlgebraicGeometry.AlgebraicSpace.CohStack
