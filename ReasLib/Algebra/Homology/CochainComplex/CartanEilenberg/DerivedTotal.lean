/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.TotalFunctoriality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Below
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cohomology
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration

/-!
# Computing Bounded-Below Right Derived Functors by Cartan--Eilenberg Totals

The total complex of a Cartan--Eilenberg resolution is a bounded-below complex of injectives.
This file connects that concrete model to the canonical pointwise and total right-derived APIs
for an arbitrary functor out of the bounded-below homotopy category.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CochainComplex.CartanEilenbergResolution

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {K : CochainComplex.Plus A} (I : CartanEilenbergResolution K)

section Computation

variable {D : Type u₂} [Category.{v₂} D]
variable (G : HomotopyCategory.Plus A ⥤ D)

variable [G.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]

end Computation

section MappedHomology

variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable (F : A ⥤ B) [F.Additive] [HasDerivedCategory.{w} B]
variable {E : Type u₃} [Category.{v₃} E]
variable (Q : HomotopyCategory.Plus A ⥤ E)
variable [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
variable [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
  (HomotopyCategory.Plus.quasiIso A)]

namespace MappedTotal

end MappedTotal

end MappedHomology

end CochainComplex.CartanEilenbergResolution
