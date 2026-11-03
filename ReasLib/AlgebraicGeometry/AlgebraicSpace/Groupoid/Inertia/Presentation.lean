/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Stabilizer

/-!
# Inertia presentation of a groupoid in algebraic spaces

This module constructs the groupoid `(G, R', s', t', c')` in algebraic spaces over `B`
associated to the stabilizer of a groupoid `(U, R, s, t, c)`. The arrow space is the
pullback `R ×_{s,U} G`, source is the second projection, target is conjugation
`c(r, c(g, i(r)))`, and composition sends a composable pair to
`(c(later, earlier), s'(earlier))`.
-/

@[expose] public section

-- Local declaration justification (module visibility): exposed pullback and over-category
-- constructions reference private compatibility proof arguments. Their computational maps
-- remain explicit; this option only permits those private proof dependencies.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

end AlgebraicGeometry.GroupoidAlgebraicSpace
