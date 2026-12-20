/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow
public import ReasLib.Algebra.Homology.Embedding.Functor
public import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# The comparison map to a bounded-below right derived functor

For an additive functor `F` between abelian categories with enough injectives
in the source, `unit` compares termwise application of `F` on a bounded-below
cochain complex with the value of its right derived functor. The comparison
is induced by the identity cochain map on the input complex.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe w

namespace BoundedInjectiveSectionsMap
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D]
variable [EnoughInjectives C] (F : C ⥤ D) [F.Additive]
variable (K : CochainComplex.Plus C)

/-- The actual bounded-derived unit on the displayed cochain complex. -/
def unit : DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj K) ⟶
    (Functor.RightDerived.Bounded.functor F).obj (DerivedCategory.Plus.Q.obj K) :=
  (DerivedCategory.Plus.quotientCompQhIso D).inv.app (F.mapCochainComplexPlus.obj K) ≫
    Functor.RightDerived.Bounded.fromCochainMap F (K := K) (𝟙 _) ≫
    (Functor.RightDerived.Bounded.functor F).map
      ((DerivedCategory.Plus.quotientCompQhIso C).hom.app K)

variable (M : C) 
variable [∀ i : ℤ, Injective (K.obj.X i)]

end BoundedInjectiveSectionsMap
