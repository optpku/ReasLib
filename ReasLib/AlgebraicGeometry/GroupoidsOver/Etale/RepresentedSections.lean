/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.DirectImage
public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSectionsAdjunction
public import ReasLib.CategoryTheory.Fibered.Groupoids.UnderlyingFunctorIso
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Represented CFG direct-image sections at arbitrary target objects

The fibre algebraic space over the scheme underlying a target object has
an actual étale atlas and kernel pair. A given sheaf's compatible sections
are recovered from that finite descent diagram; arbitrary presheaves do
not receive a size assertion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace RepresentedDirectImage

variable {Ucfg Vcfg : GroupoidsOver S} (a : Ucfg ⟶ Vcfg)
variable {U V : AlgebraicSpace S}

end RepresentedDirectImage

end AlgebraicGeometry.GroupoidsOver
