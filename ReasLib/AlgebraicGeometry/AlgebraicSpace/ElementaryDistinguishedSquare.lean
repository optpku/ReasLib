/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Complement
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale

/-!
# Elementary distinguished squares of algebraic spaces

A pair `(j : U ⟶ W, f : V ⟶ W)` is an elementary distinguished square when `j` is
an open immersion, `f` is étale, and the canonical morphism from the inverse image of
the reduced complement `T = W \ U` to `T` is an isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsElementaryDistinguishedSquare

end IsElementaryDistinguishedSquare

end AlgebraicGeometry.AlgebraicSpace
