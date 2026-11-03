/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Category

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Germ

namespace Hom.Representative

/-- The local-ring map induced by a representative of a morphism of scheme germs. -/
def stalkMap {X Y : Germ} (r : Representative X Y) :
    Y.scheme.presheaf.stalk Y.point ⟶ X.scheme.presheaf.stalk X.point :=
  (r.map_point ▸ r.hom.stalkMap (X.pointIn r.neighborhood r.mem_neighborhood)) ≫
    (r.neighborhood.stalkIso (X.pointIn r.neighborhood r.mem_neighborhood)).hom

end Hom.Representative

namespace Hom

end Hom

namespace MorphismProperty

end MorphismProperty

end AlgebraicGeometry.Scheme.Germ
