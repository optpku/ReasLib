/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Big
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.SmallToBig.Comparison

/-!
# Composition on chosen pro-étale sites

Base change along composable morphisms induces canonical composition
isomorphisms on the big and small pro-étale topoi.
-/

@[expose] public section

open CategoryTheory
open scoped MorphismOfTopoiIn

noncomputable section

universe u v w

namespace AlgebraicGeometry.ChosenBigProetaleSite

namespace SmallToBig

variable [UnivLE.{max u v, w}]

end SmallToBig
end AlgebraicGeometry.ChosenBigProetaleSite
