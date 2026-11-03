/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CartesianSystem
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseSystem
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Map

/-!
# Étale base change along affine-transition inverse systems

Stagewise base-change isomorphisms pass to the colimit of inverse images of the
coefficient sheaves on the limit cartesian square.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

end AlgebraicGeometry.Scheme.Etale.BaseChange
