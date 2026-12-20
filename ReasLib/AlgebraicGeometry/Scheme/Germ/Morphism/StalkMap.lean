/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Germ

/-!
# Stalk maps for representatives of scheme germ morphisms

A representative of a morphism from the germ of a scheme at `x` to the germ
of a scheme at `y` is a map defined on an open neighborhood of `x` that
sends `x` to `y`. Its induced map on stalks goes from the local ring at
`y` to the local ring at `x`. The definition `Hom.Representative.stalkMap`
uses the stalk map of the representative and the canonical identification of
the neighborhood stalk with the ambient source stalk.
-/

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
