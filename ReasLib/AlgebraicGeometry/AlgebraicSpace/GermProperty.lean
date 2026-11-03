/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.Scheme.GermProperty

/-!
# Étale-local properties of algebraic-space germs

Properties of scheme germs can be tested on étale scheme charts through a point of an
algebraic space. For an étale-local property, the existential and universal chart conditions
agree and recover the original property on representable algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

namespace existsEtaleAt

end existsEtaleAt

namespace forallEtaleAt

end forallEtaleAt

end AlgebraicGeometry.AlgebraicSpace
