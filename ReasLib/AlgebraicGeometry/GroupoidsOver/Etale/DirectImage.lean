/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.ModuleAdjunction
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Morphism
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsRing
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsAdjunction

/-!
# Étale direct image with correctly sized sheaf sections

Inverse image is actual continuous precomposition. Small-coefficient
direct image requires only the genuine compatible sections of sheaves
to be small; no right extension of every arbitrary presheaf is asserted.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Functor
open FiberedCategoryOver.Groupoids
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

section DirectImage

variable {X Y : GroupoidsOver S} (h : X ⟶ Y)

end DirectImage

end AlgebraicGeometry.GroupoidsOver
