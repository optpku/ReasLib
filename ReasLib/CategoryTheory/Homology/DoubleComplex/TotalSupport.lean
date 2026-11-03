/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.Support
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Total.FiniteSupport
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure
public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Support Properties of Total Complexes

This file connects objectwise support conditions on a cohomological double complex with the
existence, boundedness, and termwise injectivity properties of its coproduct total complex.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

noncomputable section

universe v u

namespace HomologicalComplex₂

namespace AntidiagonalSupport.Finite

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : HomologicalComplex₂ C (up ℤ) (up ℤ)}

end AntidiagonalSupport.Finite

section Boundedness

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : HomologicalComplex₂ C (up ℤ) (up ℤ)}
variable [K.HasTotal (up ℤ)]

namespace Total

end Total

end Boundedness

namespace Total

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K : HomologicalComplex₂ C (up ℤ) (up ℤ)} [K.HasTotal (up ℤ)]

end Total

end HomologicalComplex₂
