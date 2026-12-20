/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left
public import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Total Category of Left Resolutions

The category of left resolutions of varying objects is the full subcategory of the comma
category `(Φ.functor ↓ 𝟭 C₂)` cut out by the target morphism property.  This presentation uses
Mathlib's canonical comma and full-subcategory owners, so ordinary category structure and its
projection functors require no duplicate dependent implementation.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.LeftResolution

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

/-- The category of left resolutions of all objects in the target category. -/
@[stacks 0GSL "total category of left resolutions"]
abbrev Total (Φ : LocalizerMorphism W₁ W₂) :=
  (W₂.commaObj Φ.functor (𝟭 C₂)).FullSubcategory

namespace Total

variable {Φ : LocalizerMorphism W₁ W₂}

/-- The underlying comma-category object of a total left resolution. -/
abbrev comma (R : Total Φ) : Comma Φ.functor (𝟭 C₂) := R.obj

/-- The target object resolved by a total left resolution. -/
abbrev base (R : Total Φ) : C₂ := R.comma.right

/-- The resolving model in the source category. -/
abbrev model (R : Total Φ) : C₁ := R.comma.left

/-- The comparison from the image of the resolving model to the base object. -/
abbrev comparison (R : Total Φ) : Φ.functor.obj R.model ⟶ R.base := R.comma.hom

/-- The canonical inclusion into the ambient comma category. -/
@[stacks 0GSL "inclusion of the total left-resolution category"]
abbrev ι (Φ : LocalizerMorphism W₁ W₂) :
    Total Φ ⥤ Comma Φ.functor (𝟭 C₂) :=
  (W₂.commaObj Φ.functor (𝟭 C₂)).ι

/-- The projection sending a total left resolution to its resolved object. -/
@[stacks 0GSL "base projection of total left resolutions"]
abbrev baseFunctor (Φ : LocalizerMorphism W₁ W₂) : Total Φ ⥤ C₂ :=
  ι Φ ⋙ Comma.snd Φ.functor (𝟭 C₂)

/-- The projection sending a total left resolution to its resolving model. -/
@[stacks 0GSL "model projection of total left resolutions"]
abbrev modelFunctor (Φ : LocalizerMorphism W₁ W₂) : Total Φ ⥤ C₁ :=
  ι Φ ⋙ Comma.fst Φ.functor (𝟭 C₂)

/-- The base morphism underlying a morphism of total left resolutions. -/
abbrev baseHom {R S : Total Φ} (f : R ⟶ S) : R.base ⟶ S.base := f.hom.right

/-- The model morphism underlying a morphism of total left resolutions. -/
abbrev modelHom {R S : Total Φ} (f : R ⟶ S) : R.model ⟶ S.model := f.hom.left

/-- Construct a morphism of total left resolutions from its two components and comparison
square. -/
def homMk {R S : Total Φ} (baseHom : R.base ⟶ S.base)
    (modelHom : R.model ⟶ S.model)
    (naturality : Φ.functor.map modelHom ≫ S.comparison = R.comparison ≫ baseHom) :
    R ⟶ S :=
  ObjectProperty.homMk
    { left := modelHom
      right := baseHom
      w := naturality }

end Total

end CategoryTheory.LocalizerMorphism.LeftResolution
