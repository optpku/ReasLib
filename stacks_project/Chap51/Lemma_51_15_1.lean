/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.DepthOneQuotient
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry ENat

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 51.15.1 (1): a coherent module on a Noetherian scheme has a coherent depth-one
quotient along any subset stable under specialization. -/

/- Lemma 51.15.1 (2): two coherent depth-one quotients are related by a unique target
isomorphism compatible with their maps from the source. -/

/- Lemma 51.15.1 (3): flat pullback preserves the depth-one quotient property over the
inverse image of the specialization-stable subset. -/

end AlgebraicGeometry.Scheme.Modules
