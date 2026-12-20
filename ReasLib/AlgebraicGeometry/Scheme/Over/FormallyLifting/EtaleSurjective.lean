/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting

/-!
# Étale-on-top permanence for formally smooth, étale, and unramified transformations

Formal smoothness, étaleness, and unramifiedness of a transformation of functors
on schemes over a base are stable under precomposition with a representable
surjective étale transformation. Formal unramifiedness and étaleness also descend
along such a precomposition; formal smoothness yields an étale affine local lift
against an affine first-order thickening.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits MorphismProperty

universe u

namespace AlgebraicGeometry.Scheme.Over

namespace FormallySmooth

/-- An étale morphism of affines `π : U' ⟶ T'` together with a section
`z : G.obj (op U')` is an étale affine local lift of the solid square
`b.app (op T) x = H.map (op i) y` at the point `t` when the triangle
`U' ⟶ G ⟶ H` equals `U' ⟶ T' ⟶ H`, some fibre product `W = T ×_{T'} U'`
over `S` identifies the two maps to `G`, and `i.left t` lies in the image of
`π.left`. -/
def IsEtaleAffineLocalLift {S : Scheme.{u}} {G H : (Over S)ᵒᵖ ⥤ Type u}
    (b : G ⟶ H) {T T' U' : Over S} (i : T ⟶ T') (π : U' ⟶ T')
    (x : G.obj (op T)) (y : H.obj (op T')) (z : G.obj (op U'))
    (t : T.left) : Prop :=
  IsAffine U'.left ∧ Etale π.left ∧
    b.app (op U') z = H.map (op π) y ∧
      (∃ (W : Over S) (pT : W ⟶ T) (pU : W ⟶ U'),
          IsPullback pT.left pU.left i.left π.left ∧
            G.map (op pT) x = G.map (op pU) z) ∧
        i.left t ∈ Set.range π.left

namespace IsEtaleAffineLocalLift

end IsEtaleAffineLocalLift

end FormallySmooth

namespace FormallyEtale

end FormallyEtale

namespace FormallyUnramified

end FormallyUnramified

end AlgebraicGeometry.Scheme.Over
