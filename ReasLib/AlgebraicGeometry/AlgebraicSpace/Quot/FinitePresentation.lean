/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Functor

/-!
# The functor of finitely presented quotients

This module constructs the contravariant subfunctor `Q^{fp}_{F/X/B}` of
`Q_{F/X/B}` consisting of those kernel-identified quasi-coherent quotients
that are of finite presentation as modules on `X_T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

namespace FpPoint

end FpPoint

end AlgebraicGeometry.AlgebraicSpace.Quot
