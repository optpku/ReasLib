/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.AlgCat.Basic
public import ReasLib.Algebra.Homology.CochainDGAlgebra.DegreeZero
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial degree-zero cochain DGAs

The object `CochainDGAlgebra.ofAlgebra R A` is functorial in the ordinary `R`-algebra `A`.
This leaf owns the induced cochain-DGA homomorphisms and the resulting functor from `AlgCat R`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory ComplexShape HomologicalComplex

namespace CochainDGAlgebra

variable (R : Type u) [CommRing R]

section Maps

variable {A B C : Type v}
variable [Ring A] [Algebra R A] [Ring B] [Algebra R B]
variable [Ring C] [Algebra R C]

/-- The cochain map between degree-zero complexes induced by an algebra homomorphism. -/
noncomputable def degreeZeroMap (f : A →ₐ[R] B) :
    degreeZeroComplex R A ⟶ degreeZeroComplex R B :=
  (single (ModuleCat.{v} R) (up ℤ) 0).map (ModuleCat.ofHom f.toLinearMap)

end Maps

end CochainDGAlgebra
