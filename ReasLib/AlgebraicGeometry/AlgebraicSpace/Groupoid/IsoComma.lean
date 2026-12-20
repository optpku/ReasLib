/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Iso-comma groupoid of a morphism of groupoids in algebraic spaces

A morphism `f : Hom G H` determines a groupoid `(U'', R'', s'', t'', c'')` over the same base
`B`, with object space the pullback of `f.obj` along `H.t` and arrow space the pullback of
`G.s ≫ f.obj` along `H.t`. The first projections supply a morphism `g` to `G`, and the source
of the `R'`-factor supplies the structure map `U'' ⟶ U'`.
-/

-- Public concrete constructions use private implementation maps and Prop-valued laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.Hom

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {G H : GroupoidAlgebraicSpace B}

/-- The object space `U'' = U ×_{f, U', t'} R'` of the iso-comma groupoid. -/
def isoCommaObject (f : Hom G H) : Over B :=
  pullback f.obj H.t

/-- The arrow space `R'' = R ×_{f ∘ s, U', t'} R'` of the iso-comma groupoid. -/
def isoCommaArrow (f : Hom G H) : Over B :=
  pullback (G.s ≫ f.obj) H.t

end AlgebraicGeometry.GroupoidAlgebraicSpace.Hom
