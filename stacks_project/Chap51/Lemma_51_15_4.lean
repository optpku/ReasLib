/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.LocalExistence
public import ReasLib.AlgebraicGeometry.Scheme.Module.Depth.ExtensionAlong

import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry ENat

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 51.15.4 (1): under a local dualizing-complex hypothesis and the stated
immediate-specialization depth condition, a coherent module admits a coherent
depth-two extension along `T`. -/

/- Lemma 51.15.4 (2): two coherent depth-two extensions are related by a unique
compatible target isomorphism. -/

/- Lemma 51.15.4 (3): Cohen–Macaulay pullback preserves the depth-two
extension property over the inverse image of the specialization-stable subset. -/

end AlgebraicGeometry.Scheme.Modules
