/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Limit.FinitePresentation.IsoOverOpen

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry

/- Remark 32.21.3 (1): the reduced closed subscheme on `T` maps to the limit of a cofinal
directed inverse system of open neighborhoods, compatibly over `S`, by a closed immersion. -/

/- Remark 32.21.3 (2): with quasi-compact complements and affine transition maps, base change to
the limit is an equivalence on finite-presentation morphisms that are isomorphisms over
`U = Tᶜ`. -/

