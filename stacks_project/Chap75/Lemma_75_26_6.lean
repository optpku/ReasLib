/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RankLocus
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.LeftDerived

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ModuleDerived

noncomputable section

universe u

/- Lemma 75.26.6. The finitely presented locally closed rank locus of lowest
cohomology, with its universal base-change property and conditional closed-locus
and rank-one criteria.

The pinned spaces source writes H^0 in its final clause. We use H^a throughout,
as in the explicitly cited scheme Lemma 36.31.4 (tag 0BDL), whose statement and
proof both use degree a; the proof constructs the locus from the differential
out of degree a. -/

