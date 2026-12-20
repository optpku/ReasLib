/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal

/-!
# Descent of étale-local morphism properties

A scheme-morphism property that is étale local on source-and-target may be
tested on a single surjective étale scheme square. On represented spaces this
recovers the underlying scheme property. For representable morphisms it agrees
with the represented-pullback property under base-change stability and fppf
locality on the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- There is a commutative square with étale vertical arrows from schemes,
surjective source atlas, and top arrow satisfying `P`. -/
def etaleLocal.existsSurjectiveSquare {S : Scheme.{u}}
    (P : MorphismProperty Scheme.{u})
    {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop :=
  ∃ (U V : Over S) (a : yoneda.obj U ⟶ X.functorOfPoints)
    (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V),
    (over (@AlgebraicGeometry.Etale)).presheaf a ∧
      (over (@AlgebraicGeometry.Etale)).presheaf b ∧
        a ≫ f = yoneda.map h ≫ b ∧
          Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) a ∧
            P h.left

end AlgebraicGeometry.AlgebraicSpace
