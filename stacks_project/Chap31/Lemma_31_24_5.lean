/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Denominator.Product
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 31.24.5: for a locally Noetherian scheme `X`, an invertible
`𝒪_X`-module `ℒ`, a regular meromorphic section `s`, and a coherent module
sheaf `ℱ` with full support and no embedded associated points, the denominator
product `Iℱ` has canonical injective maps to `ℱ` and `ℱ ⊗ ℒ`; both cokernels
are supported on the denominator support. -/

