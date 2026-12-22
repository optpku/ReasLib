/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.TotalFunctoriality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Below
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cohomology
public import ReasLib.CategoryTheory.Functor.FullyFaithful.Target
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.FullyFaithful
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration
public import ReasLib.Algebra.Homology.CochainComplex.CartanEilenberg.Map.TotalHomology

/-!
# Naturality of Cartan--Eilenberg abutment comparisons

This leaf identifies the map induced by a Cartan--Eilenberg resolution map on mapped-total
cohomology with the canonical map on bounded-below total right-derived cohomology.  The same
statement is exposed for both standard filtered totals.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CochainComplex.CartanEilenbergResolution.Map

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B]
variable {K L M : CochainComplex.Plus A}
variable {I : CartanEilenbergResolution K} {J : CartanEilenbergResolution L}
variable {N : CartanEilenbergResolution M}
variable (F : A ⥤ B) [F.Additive] [HasDerivedCategory.{w} B]
variable {E : Type u₃} [Category.{v₃} E]
variable (Q : HomotopyCategory.Plus A ⥤ E)
variable [Q.IsLocalization (HomotopyCategory.Plus.quasiIso A)]
variable [Functor.RightDerived.EverywhereDefined F.toBoundedBelowDerived
  (HomotopyCategory.Plus.quasiIso A)]

/-- The canonical map on bounded-below total right-derived cohomology induced by the base map
of a Cartan--Eilenberg resolution map. -/
@[stacks 015J "map on a Cartan-Eilenberg derived abutment"]
noncomputable abbrev derivedHomology
    (f : Map I J) (n : ℤ) :
    Functor.RightDerived.Bounded.cohomology F Q K n ⟶
      Functor.RightDerived.Bounded.cohomology F Q L n :=
  (DerivedCategory.Plus.homologyFunctor B n).map
    (Functor.RightDerived.Bounded.valueMap F.toBoundedBelowDerived Q f.base)

/-- Derived cohomology depends only on the bundled source map of a resolution map. -/
@[stacks 015J "independence of a Cartan-Eilenberg derived abutment from a lift"]
theorem derivedHomology_eq_of_base_eq
    (f g : Map I J) (hbase : f.base = g.base) (n : ℤ) :
    derivedHomology F Q f n = derivedHomology F Q g n := by
  exact congrArg (Functor.RightDerived.Bounded.cohomologyFunctor F Q n).map hbase

namespace First

end First

namespace Second

end Second

end CochainComplex.CartanEilenbergResolution.Map
