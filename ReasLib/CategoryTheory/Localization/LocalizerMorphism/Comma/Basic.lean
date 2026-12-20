/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Computation

/-!
# Comma functors induced by a localizer morphism

A morphism of localizers acts both on ordinary denominator categories and on the localization
comma categories used for pointwise Kan-extension formulas.  This file owns those four functors
and their elementary object and morphism computations; comparison isomorphisms and finality are
kept in separate leaves.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace targetDenominators

/-- The image of a target denominator under a localizer morphism. -/
def obj (Φ : LocalizerMorphism W₁ W₂) {X : C₁}
    (U : MorphismProperty.Under W₁ ⊤ X) :
    MorphismProperty.Under W₂ ⊤ (Φ.functor.obj X) :=
  MorphismProperty.Under.mk ⊤ (Φ.functor.map U.hom) (Φ.map _ U.prop)

end targetDenominators

namespace targetDenominators

end targetDenominators

namespace sourceDenominators

/-- The image of a source denominator under a localizer morphism. -/
def obj (Φ : LocalizerMorphism W₁ W₂) {X : C₁}
    (U : MorphismProperty.Over W₁ ⊤ X) :
    MorphismProperty.Over W₂ ⊤ (Φ.functor.obj X) :=
  MorphismProperty.Over.mk ⊤ (Φ.functor.map U.hom) (Φ.map _ U.prop)

end sourceDenominators

namespace sourceDenominators

end sourceDenominators

/-- The functor on localization costructured-arrow categories induced by a localizer morphism. -/
@[stacks 05T5 "localizer morphism on localization costructured arrows"]
noncomputable def costructuredArrow (Φ : LocalizerMorphism W₁ W₂) (X : C₁) :
    CostructuredArrow W₁.Q (W₁.Q.obj X) ⥤
      CostructuredArrow W₂.Q (W₂.Q.obj (Φ.functor.obj X)) :=
  CostructuredArrow.map₂ (Φ.facIso W₁.Q W₂.Q).hom
    ((Φ.facIso W₁.Q W₂.Q).inv.app X)

/-- The functor on localization structured-arrow categories induced by a localizer morphism. -/
@[stacks 05T5 "localizer morphism on localization structured arrows"]
noncomputable def structuredArrow (Φ : LocalizerMorphism W₁ W₂) (X : C₁) :
    StructuredArrow (W₁.Q.obj X) W₁.Q ⥤
      StructuredArrow (W₂.Q.obj (Φ.functor.obj X)) W₂.Q :=
  StructuredArrow.map₂ ((Φ.facIso W₁.Q W₂.Q).hom.app X)
    (Φ.facIso W₁.Q W₂.Q).inv

end CategoryTheory.LocalizerMorphism
