/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.Single
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Concentrated

/-!
# Ordinary Algebras as Differential Graded Algebras

An ordinary algebra has a canonical cochain-DGA model supported in degree zero.  The underlying
complex is mathlib's single-term complex; the multiplication and unit are transported through
its canonical degree-zero identification.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory ComplexShape HomologicalComplex

namespace CochainDGAlgebra

variable (R : Type u) [CommRing R]
variable (A : Type v) [Ring A] [Algebra R A]

/-- The single-term cochain complex underlying an ordinary algebra regarded as a DGA. -/
noncomputable abbrev degreeZeroComplex : CochainComplex (ModuleCat.{v} R) ℤ :=
  (single (ModuleCat.{v} R) (up ℤ) 0).obj (ModuleCat.of R A)

/-- The canonical identification between degree zero of `degreeZeroComplex R A` and `A`. -/
noncomputable def degreeZeroIso : (degreeZeroComplex R A).X 0 ≅ ModuleCat.of R A :=
  singleObjXSelf (up ℤ) 0 (ModuleCat.of R A)

end CochainDGAlgebra
