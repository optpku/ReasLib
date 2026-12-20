/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor.Right
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointwise Right-Derived Values of Bounded-Below Complexes

This file packages the stable composite from bounded-below cochain complexes through the
homotopy quotient to pointwise right-derived values. It does not choose a localization model or
a total derived functor, so applications that only use pointwise existence need not carry either
piece of auxiliary data.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.RightDerived.Bounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
variable {D : Type u₂} [Category.{v₂} D]

/-- Pointwise right-derived values of a functor on the bounded-below homotopy category,
assembled as a functor of bounded-below cochain complexes. -/
@[stacks 05SA "bounded-below pointwise right-derived value functor"]
noncomputable abbrev pointwiseValueFunctor
    (G : HomotopyCategory.Plus A ⥤ D)
    [G.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)] :
    CochainComplex.Plus A ⥤ D :=
  HomotopyCategory.Plus.quotient A ⋙
    RightDerived.Value.functor G (HomotopyCategory.Plus.quasiIso A)

namespace pointwiseValueFunctor

end pointwiseValueFunctor

/-- The pointwise right-derived value of `G` at a bounded-below cochain complex. -/
@[stacks 05SA "bounded-below pointwise right-derived value"]
noncomputable abbrev pointwiseValue
    (G : HomotopyCategory.Plus A ⥤ D)
    [G.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]
    (K : CochainComplex.Plus A) : D :=
  (pointwiseValueFunctor G).obj K

/-- The map on bounded-below pointwise right-derived values induced by a cochain map. -/
@[stacks 05SA "bounded-below pointwise right-derived value map"]
noncomputable abbrev pointwiseValueMap
    (G : HomotopyCategory.Plus A ⥤ D)
    [G.HasPointwiseRightDerivedFunctor (HomotopyCategory.Plus.quasiIso A)]
    {K L : CochainComplex.Plus A} (f : K ⟶ L) :
    pointwiseValue G K ⟶ pointwiseValue G L :=
  (pointwiseValueFunctor G).map f

end CategoryTheory.Functor.RightDerived.Bounded
