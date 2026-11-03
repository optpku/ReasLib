/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Comparison

open AlgebraicGeometry CategoryTheory

universe u w

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [IsNoetherian X]
variable [HasDerivedCategory.{w} (SheafOfModules X.ringCatSheaf)]

/- Proposition 36.11.2 (1): for a Noetherian scheme, the canonical functor from bounded-above
complexes of coherent modules to bounded-above complexes with coherent cohomology is an
equivalence. -/

/- Proposition 36.11.2 (2): for a Noetherian scheme, the canonical functor from bounded
complexes of coherent modules to bounded complexes with coherent cohomology is an equivalence. -/

end AlgebraicGeometry.Scheme
