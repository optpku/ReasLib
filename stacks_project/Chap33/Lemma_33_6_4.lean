/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced.Criteria
import StacksCheckRecall

@[expose] public section

open scoped PerfectClosure

universe u

/- Lemma 33.6.4: for a scheme over a field of positive characteristic, geometric reducedness is
equivalent to reducedness after all field extensions, all finite purely inseparable field
extensions, the canonical first Frobenius-root extension, the perfect closure, or an algebraic
closure, and to geometric reducedness of every affine-open section algebra. -/

