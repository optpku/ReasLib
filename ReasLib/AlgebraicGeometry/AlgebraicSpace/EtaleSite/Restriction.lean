/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite
public import Mathlib.CategoryTheory.Sites.Continuous

/-!
# Small étale sites and continuous functors

This module re-exports the small étale site of an algebraic space and Mathlib's theory
of continuous functors between sites. The small étale site uses representably étale
scheme charts and covering families induced by étale covers of their underlying schemes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale

variable {S : Scheme.{u}} {W X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.SmallEtale
