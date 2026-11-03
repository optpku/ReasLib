/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiSeparated
import StacksCheckRecall

@[expose] public section

namespace AlgebraicGeometry.Scheme

/- Lemma 26.21.6: quasi-separatedness is controlled by compact intersections of affine opens
over a common affine target. -/

#check isCompact_iff_finite_and_eq_biUnion_affineOpens
#check AffineOpenCover.HasCompactIntersections

end AlgebraicGeometry.Scheme
