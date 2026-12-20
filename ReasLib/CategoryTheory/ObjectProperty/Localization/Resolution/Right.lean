/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Right Resolutions by Objects Satisfying a Property

This file specializes Mathlib's right-resolution objects to a full subcategory cut out by an
arbitrary object property.  It exposes the ambient model, comparison, morphism, and naturality
API while retaining Mathlib's resolution category.
-/

@[expose] public section

open CategoryTheory.Localization CategoryTheory.MorphismProperty

universe v u

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D]

/-- A right resolution of `X` by an object satisfying `P`, with comparison in `S`. -/
@[stacks 0GSL "right resolution by a full subcategory"]
abbrev RightResolution (P : ObjectProperty D) (S : MorphismProperty D) (X : D) :=
  (fullSubcategoryLocalizerMorphism P S).RightResolution X

/-- Every object has a right resolution by an object satisfying `P`, with comparison in `S`. -/
abbrev HasRightResolutions (P : ObjectProperty D) (S : MorphismProperty D) :=
  (fullSubcategoryLocalizerMorphism P S).HasRightResolutions

namespace RightResolution

variable {P : ObjectProperty D} {S : MorphismProperty D} {X : D}

/-- Construct a right resolution from an explicit model and comparison. -/
def mk (Y : P.FullSubcategory) (f : X ⟶ Y.obj) (hf : S f) :
    RightResolution P S X where
  X₁ := Y
  w := f
  hw := hf

/-- The bundled model satisfying `P`. -/
abbrev model (R : RightResolution P S X) : P.FullSubcategory :=
  LocalizerMorphism.RightResolution.model R

/-- The ambient object underlying the model. -/
abbrev object (R : RightResolution P S X) : D :=
  R.model.obj

/-- The comparison from the original object to the model. -/
abbrev comparison (R : RightResolution P S X) : X ⟶ R.object :=
  LocalizerMorphism.RightResolution.comparison R

/-- The morphism between the bundled models underlying a morphism of right resolutions. -/
abbrev modelHom {R R' : RightResolution P S X} (f : R ⟶ R') : R.model ⟶ R'.model :=
  LocalizerMorphism.RightResolution.modelHom f

/-- The ambient morphism underlying a morphism of right resolutions. -/
abbrev hom {R R' : RightResolution P S X} (f : R ⟶ R') : R.object ⟶ R'.object :=
  LocalizerMorphism.RightResolution.hom f

end RightResolution

end CategoryTheory.ObjectProperty

