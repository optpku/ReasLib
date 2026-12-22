/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Sequential
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor
public import ReasLib.CategoryTheory.DerivedCategory.FunctorCategory.DerivedEvaluation.Map
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Stage
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import ReasLib.CategoryTheory.Pro.Sequential.Shift
public import ReasLib.CategoryTheory.Functor.Additive.Constant
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.DerivedFunctor.Triangulated
public import ReasLib.CategoryTheory.Pro.Sequential.Isomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived tensor products of sequential module systems

@stack 091L

Sequential inverse systems of modules inherit pointwise tensoring. This leaf
records the standard availability of its fixed-factor unbounded derived tensor
functor and the stagewise pro-isomorphism compatibility of the fixed-left
factor. The construction itself is owned by `CategoryTheory.DerivedCategory`,
while generic pro-isomorphism transport remains owned by
`CategoryTheory.Pro.SequentialHom`.
-/

@[expose] public section

open CategoryTheory
open ComplexShape

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

section

variable {R : Type u} [CommRing R]

#synth HasDerivedCategory (SequentialInverseSystem (ModuleCat R))

end

end CategoryTheory.DerivedCategory
