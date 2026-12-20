/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Left Resolutions by Objects Satisfying a Property

This file specializes Mathlib's left-resolution objects to a full subcategory cut out by an
arbitrary object property.  It exposes the ambient model, comparison, morphism, and naturality
API while retaining Mathlib's resolution category.
-/

@[expose] public section

open CategoryTheory.Localization CategoryTheory.MorphismProperty

universe v u

namespace CategoryTheory.ObjectProperty

variable {D : Type u} [Category.{v} D]

/-- A left resolution of `X` by an object satisfying `P`, with comparison in `S`. -/
@[stacks 0GSL "left resolution by a full subcategory"]
abbrev LeftResolution (P : ObjectProperty D) (S : MorphismProperty D) (X : D) :=
  (fullSubcategoryLocalizerMorphism P S).LeftResolution X

/-- Every object has a left resolution by an object satisfying `P`, with comparison in `S`. -/
abbrev HasLeftResolutions (P : ObjectProperty D) (S : MorphismProperty D) :=
  (fullSubcategoryLocalizerMorphism P S).HasLeftResolutions

namespace LeftResolution

variable {P : ObjectProperty D} {S : MorphismProperty D} {X : D}

/-- Construct a left resolution from an explicit model and comparison. -/
def mk (Y : P.FullSubcategory) (f : Y.obj ⟶ X) (hf : S f) :
    LeftResolution P S X where
  X₁ := Y
  w := f
  hw := hf

/-- The bundled model satisfying `P`. -/
abbrev model (R : LeftResolution P S X) : P.FullSubcategory :=
  LocalizerMorphism.LeftResolution.model R

/-- The ambient object underlying the model. -/
abbrev object (R : LeftResolution P S X) : D :=
  R.model.obj

/-- The comparison from the model to the original object. -/
abbrev comparison (R : LeftResolution P S X) : R.object ⟶ X :=
  LocalizerMorphism.LeftResolution.comparison R

/-- The morphism between the bundled models underlying a morphism of left resolutions. -/
abbrev modelHom {R R' : LeftResolution P S X} (f : R ⟶ R') : R.model ⟶ R'.model :=
  LocalizerMorphism.LeftResolution.modelHom f

/-- The ambient morphism underlying a morphism of left resolutions. -/
abbrev hom {R R' : LeftResolution P S X} (f : R ⟶ R') : R.object ⟶ R'.object :=
  LocalizerMorphism.LeftResolution.hom f

end LeftResolution

end CategoryTheory.ObjectProperty

