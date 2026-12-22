/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Adjunction.LeftExact
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Properties of topos morphisms

Embeddings (full+faithful direct image), surjections (faithful inverse image),
localic morphisms (both), and connected morphisms (full+faithful inverse image).
-/

@[expose] public section

universe u₁ u₂ u₃ v₁ v₂ v₃ w

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace MorphismOfTopoiIn

/-- A morphism of topoi is a surjection when its inverse image is faithful. -/
class IsSurjection (f : MorphismOfTopoiIn J K) : Prop where
  faithful : f.inverseImage.Faithful

/-- A morphism of topoi is localic when it is both an embedding and a surjection. -/
class IsLocalic (f : MorphismOfTopoiIn J K) : Prop extends IsEmbedding f, IsSurjection f

/-- A morphism of topoi is connected when its inverse image is fully faithful. -/
class IsConnected (f : MorphismOfTopoiIn J K) : Prop where
  full : f.inverseImage.Full
  faithful : f.inverseImage.Faithful

end MorphismOfTopoiIn

end CategoryTheory
