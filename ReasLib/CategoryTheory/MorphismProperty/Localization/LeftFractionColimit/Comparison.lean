/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Localization.HomEquiv
public import ReasLib.CategoryTheory.MorphismProperty.Localization.LeftFractionColimit.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing the left-fraction Hom-colimit with localization models

The explicit quotient presentation is transported to an arbitrary localization model.  This
leaf also records the canonical-localization isomorphism and all coprojection computations.
-/

@[expose] public section

universe v u vD uD

namespace CategoryTheory.MorphismProperty.LeftFraction.Localization

open Limits

variable {C : Type u} [Category.{v} C]
variable {D : Type uD} [Category.{vD} D]

/-- The data-clean equivalence from the concrete target-denominator colimit
model to the Hom-set in any localization model of `W`.  It is obtained by
first passing to the canonical quotient of left fractions and then transporting
along the universal localization comparison. -/
noncomputable def homColimit.typeEquivTo
    (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [W.HasLeftCalculusOfFractions] (X Y : C) :
    (homDiagram W X Y).ColimitType ≃ (L.obj X ⟶ L.obj Y) :=
  (homColimit.typeEquiv W X Y).trans
    (CategoryTheory.Localization.homEquiv (X := X) (Y := Y) W (Q W) L)

/-- The left-fraction Hom-colimit computes the Hom-set in any localization model of `W`. -/
noncomputable def homColimit.equivTo
    (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] [W.HasLeftCalculusOfFractions] (X Y : C) :
    (colimit (homDiagram W X Y) : Type (max u v)) ≃ (L.obj X ⟶ L.obj Y) :=
  (Limits.Types.colimitEquivColimitType (homDiagram W X Y)).trans
    (homColimit.typeEquivTo L W X Y)

/-- For a morphism property `W` with a left calculus of fractions, the localized Hom-set
`((Q W).obj X ⟶ (Q W).obj Y)` is canonically isomorphic to the filtered colimit of
`ULift (X ⟶ Y')` over denominators `s : Y ⟶ Y'` in
`MorphismProperty.Under W ⊤ Y`. -/
@[stacks 05Q1 "localized Hom-set as a filtered colimit over target denominators"]
noncomputable def homColimit.iso
    (W : MorphismProperty C) [W.HasLeftCalculusOfFractions] (X Y : C) :
    colimit (homDiagram W X Y) ≅ ((Q W).obj X ⟶ (Q W).obj Y) :=
  (homColimit.equiv W X Y).toIso

/- Proof strategy: rewrite the abstract coprojection with
`Limits.Types.colimitEquivColimitType_apply`, unfold `homColimit.typeEquiv` and
`colimitTypeToHom`, and use the defining computation of
`Functor.descColimitType` on `Functor.ιColimitType`. -/

end CategoryTheory.MorphismProperty.LeftFraction.Localization
