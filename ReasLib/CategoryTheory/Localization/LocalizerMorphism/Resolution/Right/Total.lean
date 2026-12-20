/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right
public import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Total Category of Right Resolutions

The category of right resolutions of varying objects is the full subcategory of the comma
category `(𝟭 C₂ ↓ Φ.functor)` cut out by the target morphism property.  This presentation uses
Mathlib's canonical comma and full-subcategory owners, so ordinary category structure and its
projection functors require no duplicate dependent implementation.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.RightResolution

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

/-- The category of right resolutions of all objects in the target category. -/
@[stacks 0GSL "total category of right resolutions"]
abbrev Total (Φ : LocalizerMorphism W₁ W₂) :=
  (W₂.commaObj (𝟭 C₂) Φ.functor).FullSubcategory

namespace Total

variable {Φ : LocalizerMorphism W₁ W₂}

/-- The underlying comma-category object of a total right resolution. -/
abbrev comma (R : Total Φ) : Comma (𝟭 C₂) Φ.functor := R.obj

/-- The target object resolved by a total right resolution. -/
abbrev base (R : Total Φ) : C₂ := R.comma.left

/-- The resolving model in the source category. -/
abbrev model (R : Total Φ) : C₁ := R.comma.right

/-- The comparison from the base object to the image of the resolving model. -/
abbrev comparison (R : Total Φ) : R.base ⟶ Φ.functor.obj R.model := R.comma.hom

/-- The canonical inclusion into the ambient comma category. -/
@[stacks 0GSL "inclusion of the total right-resolution category"]
abbrev ι (Φ : LocalizerMorphism W₁ W₂) :
    Total Φ ⥤ Comma (𝟭 C₂) Φ.functor :=
  (W₂.commaObj (𝟭 C₂) Φ.functor).ι

/-- The projection sending a total right resolution to its resolved object. -/
@[stacks 0GSL "base projection of total right resolutions"]
abbrev baseFunctor (Φ : LocalizerMorphism W₁ W₂) : Total Φ ⥤ C₂ :=
  ι Φ ⋙ Comma.fst (𝟭 C₂) Φ.functor

/-- The projection sending a total right resolution to its resolving model. -/
@[stacks 0GSL "model projection of total right resolutions"]
abbrev modelFunctor (Φ : LocalizerMorphism W₁ W₂) : Total Φ ⥤ C₁ :=
  ι Φ ⋙ Comma.snd (𝟭 C₂) Φ.functor

/-- The base morphism underlying a morphism of total right resolutions. -/
abbrev baseHom {R S : Total Φ} (f : R ⟶ S) : R.base ⟶ S.base := f.hom.left

/-- The model morphism underlying a morphism of total right resolutions. -/
abbrev modelHom {R S : Total Φ} (f : R ⟶ S) : R.model ⟶ S.model := f.hom.right

/-- Construct a morphism of total right resolutions from its two components and comparison
square. -/
def homMk {R S : Total Φ} (baseHom : R.base ⟶ S.base)
    (modelHom : R.model ⟶ S.model)
    (naturality : R.comparison ≫ Φ.functor.map modelHom = baseHom ≫ S.comparison) :
    R ⟶ S :=
  ObjectProperty.homMk
    { left := baseHom
      right := modelHom
      w := naturality.symm }

end Total

end CategoryTheory.LocalizerMorphism.RightResolution
