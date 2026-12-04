/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImageStalk

/-!
# Pointed neighborhoods and étale inverse image

This module reexports strict henselian neighborhoods with normalized
lifts to pointed étale objects. It also exposes the image of a geometric
point under a scheme morphism, the point used on the target when comparing
stalks with those of the inverse-image sheaf on the source.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {S' S : Scheme.{u}} (g : S' ⟶ S)
variable [HasWeakSheafify S'.smallEtaleTopology (Type u)]
variable [∀ P : S.Etaleᵒᵖ ⥤ Type u,
  (smallEtalePullback g).op.HasLeftKanExtension P]

end AlgebraicGeometry.Scheme
