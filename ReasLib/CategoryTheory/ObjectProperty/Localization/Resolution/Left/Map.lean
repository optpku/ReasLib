/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.Localization.Resolution.Left
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Left.Map
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps of Left Resolutions by an Object Property

This file specializes maps of localizer-morphism left resolutions to models in a full
subcategory.  The model morphism stays bundled, while `Map.hom` exposes its ambient image.
-/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty.LeftResolution

variable {D : Type u} [Category.{v} D]
  {P : ObjectProperty D} {S : MorphismProperty D}

/-- A map between property-indexed left resolutions over a morphism of target objects. -/
@[stacks 0GSL "map of property-indexed left resolutions"]
abbrev Map {X Y : D} (f : X ⟶ Y)
    (R : LeftResolution P S X) (R' : LeftResolution P S Y) :=
  LocalizerMorphism.LeftResolution.Map f R R'

namespace Map

variable {X Y Z T : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ T}
  {R : LeftResolution P S X} {R' : LeftResolution P S Y}
  {R'' : LeftResolution P S Z} {R''' : LeftResolution P S T}

/-- Construct a map of property-indexed left resolutions from a morphism of bundled models and
its comparison square. -/
def mk (modelHom : R.model ⟶ R'.model)
    (comparison_naturality :
      P.ι.map modelHom ≫ R'.comparison = R.comparison ≫ f) : Map f R R' :=
  LocalizerMorphism.LeftResolution.Map.mk modelHom comparison_naturality

/-- The bundled model morphism underlying a map of property-indexed left resolutions. -/
abbrev modelHom (m : Map f R R') : R.model ⟶ R'.model :=
  LocalizerMorphism.LeftResolution.Map.modelHom m

/-- The ambient morphism underlying a map of property-indexed left resolutions. -/
abbrev hom (m : Map f R R') : R.object ⟶ R'.object :=
  LocalizerMorphism.LeftResolution.Map.hom m

/-- The identity map of a property-indexed left resolution. -/
abbrev id (R : LeftResolution P S X) : Map (𝟙 X) R R :=
  LocalizerMorphism.LeftResolution.Map.id R

/-- Compose maps of property-indexed left resolutions. -/
abbrev comp (m : Map f R R') (n : Map g R' R'') : Map (f ≫ g) R R'' :=
  LocalizerMorphism.LeftResolution.Map.comp m n

/-- Reindex a map of property-indexed left resolutions along an equality of target maps. -/
abbrev reindex {f' : X ⟶ Y} (e : f = f') (m : Map f R R') : Map f' R R' :=
  LocalizerMorphism.LeftResolution.Map.reindex e m

/-- Regard a morphism in one left-resolution fiber as a map over the identity. -/
abbrev ofHom {R R' : LeftResolution P S X} (m : R ⟶ R') : Map (𝟙 X) R R' :=
  LocalizerMorphism.LeftResolution.Map.ofHom m

/-- Regard a map over the identity as a morphism in one left-resolution fiber. -/
abbrev toHom {R R' : LeftResolution P S X} (m : Map (𝟙 X) R R') : R ⟶ R' :=
  LocalizerMorphism.LeftResolution.Map.toHom m

/-- Morphisms in one left-resolution fiber are equivalent to maps over the identity. -/
abbrev homEquiv {R R' : LeftResolution P S X} : (R ⟶ R') ≃ Map (𝟙 X) R R' :=
  LocalizerMorphism.LeftResolution.Map.homEquiv

end Map

end CategoryTheory.ObjectProperty.LeftResolution
