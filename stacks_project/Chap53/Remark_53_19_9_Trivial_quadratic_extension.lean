/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.RingTheory.LocalRing.Nodal.TrivialQuadraticExtension
public import ReasLib.AlgebraicGeometry.Scheme.NodalLocalRing.TrivialQuadraticExtension

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial
open AlgebraicGeometry.SchemeOverField
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.Scheme.Hom.PointsOver
open scoped AlgebraicGeometry

universe u v w

/- Remark 53.19.9 (Trivial quadratic extension) (1): for a nodal local `k`-algebra, the
quadratic residue-field algebra splits exactly when the quadratic form is `xy`, the local ring
has two branches, its normalization has two maximal ideals, and its completed local ring is the
`k`-algebra `κ[[x, y]]/(xy)`. -/

/- Remark 53.19.9 (Trivial quadratic extension) (2): for a locally Noetherian scheme over `k`,
at a nodal point the splitting condition is equivalent to having exactly two normalization
points over that point, each with residue field equal to the residue field at the original point
via the induced residue-field map. -/

