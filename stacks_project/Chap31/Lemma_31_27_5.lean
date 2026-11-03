/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
import StacksCheckRecall

open AlgebraicGeometry
open CategoryTheory.MonoidalCategory

universe u

/- Lemma 31.27.5: on a locally Noetherian integral scheme, the tensor product of two nonzero
meromorphic sections of invertible modules is nonzero, its Weil divisor is the sum of their Weil
divisors, and the canonical Weil divisor class is additive under tensor product. -/

