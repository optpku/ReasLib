/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityChart
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.RestrictionTopos
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Glueing sheaves on small étale sites of algebraic spaces

A sheaf of sets on `X_étale` determines a sheaf on `U_étale` for every object
`U` of `X_étale`, together with inverse-image transition isomorphisms along
morphisms of `X_étale`. This module packages those compatible systems.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtaleGlueing

variable {S : Scheme.{u}}

namespace Object

variable {X : AlgebraicSpace S}

end Object

namespace Hom

variable {X : AlgebraicSpace S}

end Hom

namespace Object

variable {X : AlgebraicSpace S}

end Object

variable {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.SmallEtaleGlueing
