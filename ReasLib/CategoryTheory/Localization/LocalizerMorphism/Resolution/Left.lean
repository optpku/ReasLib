/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Localization.Resolution
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial API for Left Resolutions

This file exposes the data carried by Mathlib's category of left resolutions of a localizer
morphism.  In particular, the resolving objects and their images in the target category vary
functorially, and the comparison maps form a natural transformation.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.LeftResolution

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂} {X₂ : C₂}

/-- The resolving object in the source category of a localizer morphism. -/
abbrev model (R : Φ.LeftResolution X₂) : C₁ :=
  R.X₁

/-- The comparison from the image of a resolving model to the target object. -/
abbrev comparison (R : Φ.LeftResolution X₂) : Φ.functor.obj R.model ⟶ X₂ :=
  R.w

/-- The morphism of resolving models underlying a morphism of left resolutions. -/
abbrev modelHom {R R' : Φ.LeftResolution X₂} (f : R ⟶ R') : R.model ⟶ R'.model :=
  f.f

/-- The image in the target category of a morphism of resolving models. -/
abbrev hom {R R' : Φ.LeftResolution X₂} (f : R ⟶ R') :
    Φ.functor.obj R.model ⟶ Φ.functor.obj R'.model :=
  Φ.functor.map (modelHom f)

end CategoryTheory.LocalizerMorphism.LeftResolution

