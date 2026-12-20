/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Rebase functor for thickenings over a scheme

A morphism `g : X ⟶ Y` induces a functor from thickenings over `X` to
thickenings over `Y`. The functor postcomposes the structure maps of the
closed subscheme and the ambient scheme with `g`. It sends a morphism of
thickenings to the same commutative square viewed over `Y`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Thickening.Over

/-- Postcomposition along `g : X ⟶ Y` rebases a thickening over `X` to a thickening over
`Y`, without changing its underlying thickening of schemes. -/
def map {X Y : Scheme.{u}} (g : X ⟶ Y) :
    Thickening.Over X ⥤ Thickening.Over Y :=
  MorphismProperty.Comma.lift
    (MorphismProperty.Arrow.forget
        (MorphismProperty.inverseImage (@IsThickening)
          (CategoryTheory.Over.forget X)) ⊤ ⊤ ⋙
      (CategoryTheory.Over.map g).mapArrow)
    (fun T ↦ T.prop) (fun f ↦ f.prop_hom_left) (fun f ↦ f.prop_hom_right)

end AlgebraicGeometry.Thickening.Over
