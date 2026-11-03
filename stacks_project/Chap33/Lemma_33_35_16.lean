/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ProjectiveSpace.HilbertPolynomial

@[expose] public section

universe u

/- Lemma 33.35.16: Let `k` be a field, let `n : ℕ`, let `ℱ` be a coherent sheaf on
standard projective `n`-space over `k`, and let `P : Polynomial ℚ` be its Hilbert polynomial.
Then for all sufficiently large integers `d`, `P(d)` equals the dimension of the zeroth
cohomology of the canonical twist `ℱ(d)`. -/

