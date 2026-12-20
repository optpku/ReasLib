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
# Functorial API for Right Resolutions

This file exposes the data carried by Mathlib's category of right resolutions of a localizer
morphism.  In particular, the resolving objects and their images in the target category vary
functorially, and the comparison maps form a natural transformation.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.RightResolution

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂} {X₂ : C₂}

/-- The resolving object in the source category of a localizer morphism. -/
abbrev model (R : Φ.RightResolution X₂) : C₁ :=
  R.X₁

/-- The comparison from the target object to the image of its resolving model. -/
abbrev comparison (R : Φ.RightResolution X₂) : X₂ ⟶ Φ.functor.obj R.model :=
  R.w

/-- The morphism of resolving models underlying a morphism of right resolutions. -/
abbrev modelHom {R R' : Φ.RightResolution X₂} (f : R ⟶ R') : R.model ⟶ R'.model :=
  f.f

/-- The image in the target category of a morphism of resolving models. -/
abbrev hom {R R' : Φ.RightResolution X₂} (f : R ⟶ R') :
    Φ.functor.obj R.model ⟶ Φ.functor.obj R'.model :=
  Φ.functor.map (modelHom f)

end CategoryTheory.LocalizerMorphism.RightResolution

