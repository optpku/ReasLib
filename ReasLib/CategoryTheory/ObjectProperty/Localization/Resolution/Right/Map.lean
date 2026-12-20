/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.Resolution.Right
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Right Resolutions by an Object Property

This file specializes maps of localizer-morphism right resolutions to models in a full
subcategory.  The model morphism stays bundled, while `Map.hom` exposes its ambient image.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty.RightResolution

variable {D : Type u} [Category.{v} D]
  {P : ObjectProperty D} {S : MorphismProperty D}

/-- A map between property-indexed right resolutions over a morphism of target objects. -/
@[stacks 0GSL "map of property-indexed right resolutions"]
abbrev Map {X Y : D} (f : X ⟶ Y)
    (R : RightResolution P S X) (R' : RightResolution P S Y) :=
  LocalizerMorphism.RightResolution.Map f R R'

namespace Map

variable {X Y Z T : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ T}
  {R : RightResolution P S X} {R' : RightResolution P S Y}
  {R'' : RightResolution P S Z} {R''' : RightResolution P S T}

/-- Construct a map of property-indexed right resolutions from a morphism of bundled models
and its comparison square. -/
def mk (modelHom : R.model ⟶ R'.model)
    (comparison_naturality :
      R.comparison ≫ P.ι.map modelHom = f ≫ R'.comparison) : Map f R R' :=
  LocalizerMorphism.RightResolution.Map.mk modelHom comparison_naturality

/-- The bundled model morphism underlying a map of property-indexed right resolutions. -/
abbrev modelHom (m : Map f R R') : R.model ⟶ R'.model :=
  LocalizerMorphism.RightResolution.Map.modelHom m

/-- The ambient morphism underlying a map of property-indexed right resolutions. -/
abbrev hom (m : Map f R R') : R.object ⟶ R'.object :=
  LocalizerMorphism.RightResolution.Map.hom m

/-- The identity map of a property-indexed right resolution. -/
abbrev id (R : RightResolution P S X) : Map (𝟙 X) R R :=
  LocalizerMorphism.RightResolution.Map.id R

/-- Compose maps of property-indexed right resolutions. -/
abbrev comp (m : Map f R R') (n : Map g R' R'') : Map (f ≫ g) R R'' :=
  LocalizerMorphism.RightResolution.Map.comp m n

/-- Reindex a map of property-indexed right resolutions along an equality of target maps. -/
abbrev reindex {f' : X ⟶ Y} (e : f = f') (m : Map f R R') : Map f' R R' :=
  LocalizerMorphism.RightResolution.Map.reindex e m

/-- Regard a morphism in one right-resolution fiber as a map over the identity. -/
abbrev ofHom {R R' : RightResolution P S X} (m : R ⟶ R') : Map (𝟙 X) R R' :=
  LocalizerMorphism.RightResolution.Map.ofHom m

/-- Regard a map over the identity as a morphism in one right-resolution fiber. -/
abbrev toHom {R R' : RightResolution P S X} (m : Map (𝟙 X) R R') : R ⟶ R' :=
  LocalizerMorphism.RightResolution.Map.toHom m

/-- Morphisms in one right-resolution fiber are equivalent to maps over the identity. -/
abbrev homEquiv {R R' : RightResolution P S X} : (R ⟶ R') ≃ Map (𝟙 X) R R' :=
  LocalizerMorphism.RightResolution.Map.homEquiv

end Map

end CategoryTheory.ObjectProperty.RightResolution
