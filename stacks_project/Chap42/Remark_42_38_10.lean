/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.RankDecomposition

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped DirectSum

noncomputable section

universe u

/- Remark 42.38.10 (1): A finite locally free module has a clopen rank-`r` locus. -/

/- Remark 42.38.10 (2): Membership in the rank-`r` locus is characterized by fiber rank. -/

/- Remark 42.38.10 (3): The clopen rank loci cover the scheme. -/

/- Remark 42.38.10 (4): Distinct clopen rank loci are disjoint. -/

/- Remark 42.38.10 (5): Rank loci commute with locally finite-type pullback. -/

/- Remark 42.38.10 (6): The canonical global Chern class restricts to the fixed-rank
operation on each rank locus and vanishes above that rank. -/

/- Remark 42.38.10 (7): The rankwise finite Chern sums define the total Chern class
in completed Chow cohomology. -/

/- On each rank locus, the coefficients of the total Chern class are the
fixed-rank components up to the rank and vanish above it. -/

/- Remark 42.38.10 (8): The rank operation restricts to the scalar `r` on the
rank-`r` locus. -/

/- Remark 42.38.10 (9): Every canonical Chern class is central in Chow cohomology. -/

/- Remark 42.38.10 (10): The rank class is central in Chow cohomology. -/

