/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Devissage
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Homology
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude.Retracts
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude.Single
public import ReasLib.CategoryTheory.DerivedCategory.InjectiveAmplitude.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite injective dimension from bounded data

Finite injective dimension can be assembled either from the finitely many cohomology objects of a
bounded derived object or from the terms of a bounded representative.  These statements are
formulated for any abelian category with enough injectives; module categories are immediate
specializations.

@stack 0A5V
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable [HasDerivedCategory.{w} C]

end CategoryTheory.DerivedCategory
