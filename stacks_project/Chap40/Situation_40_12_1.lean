/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer.Immersion

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

variable {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}

/- Situation 40.12.1 (1): the stabilizer of a groupoid scheme is canonically a group
scheme over its object scheme. -/

/- Situation 40.12.1 (2): the stabilizer is a locally closed subscheme of the arrow
scheme. -/

/- Situation 40.12.1 (3): the map
`h : U' ×_{g, G.U, G.t} G.R ⟶ G.U` is the second projection followed by the source map. -/
@[stacks 04MY] #check
  (AlgebraicGeometry.GroupoidScheme.saturationMap_def G :
    ∀ g : U' ⟶ G.U,
      AlgebraicGeometry.GroupoidScheme.saturationMap G g =
        Limits.pullback.snd g G.t ≫ G.s)

#check
  (AlgebraicGeometry.GroupoidScheme.saturationMap G :
    (g : U' ⟶ G.U) → Limits.pullback g G.t ⟶ G.U)

/- Situation 40.12.1 (4): the source fibre of the restricted groupoid is the
residue-field base change of the fibre of `saturationMap G g` at `g.left u'`. -/

/- Situation 40.12.1 (5): the identity arrow `G.e(u)` as a point of the
scheme-theoretic source fibre at `u`. -/

/- Situation 40.12.1 (6): the identity arrow `G.e(u)` as a point of the
scheme-theoretic stabilizer fibre at `u`. -/

/- Situation 40.12.1 (7): the restriction map sends the restricted identity arrow at
`u'` to the original identity arrow at `g.left u'`. -/

/- Situation 40.12.1 (8): the restricted source-fibre identity point maps to the
original source-fibre identity point. -/

/- Situation 40.12.1 (9): the restricted stabilizer-fibre identity point maps to the
original stabilizer-fibre identity point. -/

end AlgebraicGeometry.GroupoidScheme
